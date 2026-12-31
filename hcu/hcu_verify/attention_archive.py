"""Recheck the public projection of one six-case gfx938 FlashAttention run.

No timestamps, executable code, machine instructions or system trace are
needed to check the projection. The original extraction is a trusted input.
"""

import argparse
import json
from hashlib import sha256
from pathlib import Path

from . import control_archive, dense, main_isa, payload
from .attention import CASES, FAMILIES, collect, measurements
from .capture import require
from .dot import TEXT, analyze, certificate
from .pipeline import compare, encode, save

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "tests/attention.json"
DIGEST = "e1cb854c7304cc5efcafcaa076d0209a5f5895187884a741c11038b7cebeab86"


def project(root):
    """Use the real dispatch checks and local ISA analysis before export."""
    report = collect(root)
    stats = report["static"]
    functions = {}
    calls = []
    for job in report["dispatch"]:
        row = []
        for role, name in zip(FAMILIES, job["symbols"], strict=True):
            info = stats["symbols"][name]
            key = info["code"]
            item = dict(family=role, instructions=info["instructions"])
            require(functions.setdefault(key, item) == item, "ambiguous code role")
            row.append(key)
        calls.append(row)
    raw = json.loads((root / "observations.json").read_bytes())
    obs = {k: raw[k] for k in ("version", "torch", "source")}
    obs["cases"] = []
    for c in raw["cases"]:
        item = {
            k: c[k]
            for k in ("name", "qs", "ks", "h", "hk", "d", "causal", "window", "dtype")
        }
        item["checks"] = {
            k: {
                field: c["checks"][k][field]
                for field in ("count", "maximum", "rms", "violations")
            }
            for k in ("out", "dq", "dk", "dv")
        }
        obs["cases"].append(item)
    return {
        "observations": obs,
        "calls": calls,
        "functions": functions,
        "dots": analyze(root, report),
        "extension": stats["extension"],
        "inputs": report["inputs"],
    }


def validate(data):
    source = (ROOT / "examples/attention/probe.py").read_bytes()
    report = measurements(data["observations"], source)
    functions, calls, dots = data["functions"], data["calls"], data["dots"]
    require(len(calls) == len(CASES) and len(functions) == 15, "missing dispatch")
    require(set(dots) == set(TEXT), "dot variant inventory")
    require(
        {code for row in calls for code in row} == functions.keys(),
        "unused or unknown function",
    )
    for case, row in zip(CASES, calls, strict=True):
        require(
            [functions[code]["family"] for code in row] == list(FAMILIES),
            "dispatch roles",
        )
        require(row[1] in dots, "unbound dot kernel")
        rec = dots[row[1]]
        frag = rec["local"]
        width = case[5] // 8
        dtype = "fp16" if case[0] == "local" else "bf16"
        require(
            frag["width"] == width and frag["dtype"] == dtype,
            "wrong dot specialization",
        )
        loads = frag["loads"]
        rows = rec["reductions"]
        require(len(frag["products"]) == len(rows) == 4, "dot rows")
        require(len(loads) == width and loads == sorted(set(loads)), "dot loads")
        for i, reduction in enumerate(rows):
            require(
                0
                <= loads[0]
                <= loads[-1]
                < reduction["first"]
                < reduction["store"]
                < functions[row[1]]["instructions"]
                and reduction["offset"] == 128 * i,
                "dot load/store schedule",
            )
    return {
        **report,
        "calls": sum(map(len, calls)),
        "functions": len(functions),
        "source_records": data["inputs"],
        "extension": data["extension"],
        "scope": "archived aggregate errors and extracted dot fragments and main MMAC chains; no object or device execution",
    }


def launches(calls, dense_rows, causal, *, require_statistics=False, require_gain=False):
    """Recheck observed predicates against the archived dispatch identities."""
    grids = ([2, 2, 1], [1, 1, 2], [2, 2, 1], [1, 2, 1])
    inputs = ([1, 0, 256, 0, 1, 15, 15, 15, 0], None,
              [1, 0, 128, 0, 15, 31, 31, 31, 31],
              [1, 0, 128, 0, 15, 15, 15, 15, 15])
    expected = {}
    for key, grid, flags in zip(calls[0], grids, inputs, strict=True):
        row = dict(grid=grid, block=[256, 1, 1], lengths=[128, 128], null=[1, 1, 1])
        if flags is not None:
            row["inputs"] = flags
        expected[key] = row
    require(dense_rows == expected, "D64 launch mismatch")
    layout = dict(key=calls[1][1], flags=0xfff, lse=0xfff, forward=0xff,
                  outputs=0xffff, window=13, sequence=31, grid=[2, 1, 2],
                  block=[256, 1, 1], lengths=[129, 129])
    # The first archived launch predates these two measurements. Never
    # infer them from a successful pointer comparison.
    extended = "normalization" in causal or "stat_inputs" in causal
    gain = "gain_words" in causal
    if require_statistics or extended or gain or require_gain:
        layout.update(normalization=3, stat_inputs=0x3fff)
    if gain or require_gain:
        layout.update(gain_words=[0x3e0293ee, 0x3e0293ee, 0x3db504f3, 0x3db504f3])
    require(causal == layout, "D128 launch or interval mismatch")
    return dict(statistic_inputs_observed=extended, gain_words_observed=gain,
                dense=sha256(encode(dense_rows)).hexdigest(),
                causal_dot=sha256(encode(causal)).hexdigest())


def verify(target, replay=False):
    raw = DATA.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "attention fixture changed")
    data = json.loads(raw)
    stats = validate(data)
    stats["observed_abi"] = launches(
        data["calls"], json.loads(DATA.with_name("attention_launch.json").read_bytes()),
        json.loads(DATA.with_name("attention_causal_launch.json").read_bytes()), require_statistics=True, require_gain=True)
    files = certificate(data["dots"], data["inputs"])
    files["Main.lean"], main = main_isa.certificate(data)
    files["Synchrony.lean"], control = control_archive.certificate(data)
    files["Dense.lean"], loops = dense.certificate(data)
    files["Payload.lean"], packed = payload.certificate(data)
    report = {
        **stats,
        "dense": loops,
        "payload": packed,
        "main": main,
        "control": control,
        "fixture": DIGEST,
        "proof": sha256(files["Dot.lean"]).hexdigest(),
    }
    files["summary.json"] = encode(report)
    if replay:
        compare(target, files)
    else:
        target.mkdir(parents=True, exist_ok=False)
        save(target, files)
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("check", "replay", "export"))
    cli.add_argument("target", type=Path)
    cli.add_argument("--from-run", type=Path)
    args = cli.parse_args()
    if args.action == "export":
        if not args.from_run:
            cli.error("export requires --from-run")
        data = project(args.from_run)
        validate(data)
        with args.target.open("xb") as out:
            out.write(encode(data))
    else:
        if args.from_run:
            cli.error("--from-run is for export only")
        print(verify(args.target, args.action == "replay"))
