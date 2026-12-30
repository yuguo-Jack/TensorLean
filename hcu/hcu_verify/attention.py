"""Check aggregate FP64 comparisons and HIPOPS dispatches for the attention probe."""

import argparse
from collections import Counter
import re
from hashlib import sha256
import json
import math
from pathlib import Path

from .capture import require
from .pipeline import compare, encode, save

CASES = (
    ("dense", [128], [128], 2, 2, 64, False),
    ("causal", [129], [129], 2, 2, 128, True),
    ("gqa", [33], [131], 4, 2, 64, True),
    ("empty_prefix", [67], [49], 2, 2, 64, True),
    ("local", [64], [96], 2, 2, 64, False),
    ("varlen", [15, 64, 37], [33, 64, 97], 4, 2, 64, True),
)
FAMILIES = (
    "flash_fwd_kernel_16x64_prefetch",
    "flash_bwd_dot_do_o_kernel",
    "flash_bwd_dk_dv_trans_16x64_prefetch",
    "flash_bwd_dq_loop_16x64_prefetch_seqq_parallel_kernel",
)


def measurements(obs, source):
    require(obs["source"] == sha256(source).hexdigest(), "wrong attention driver")
    require(len(obs["cases"]) == len(CASES), "incomplete case set")
    totals = {k: 0 for k in ("out", "dq", "dk", "dv")}
    worst = {k: 0.0 for k in totals}
    for i, (name, qs, ks, h, hk, d, causal) in enumerate(CASES):
        c = obs["cases"][i]
        half = name == "local"
        require(
            (c["name"], c["qs"], c["ks"], c["h"], c["hk"], c["d"], c["causal"])
            == CASES[i],
            "shape or mask changed",
        )
        require(
            c["window"] == ([11, 3] if half else [-1, -1])
            and c["dtype"] == ("torch.float16" if half else "torch.bfloat16"),
            "wrong precision/window",
        )
        for key in totals:
            stat = c["checks"][key]
            count = sum(qs) * h * d if key in ("out", "dq") else sum(ks) * hk * d
            require(
                stat["count"] == count and stat["violations"] == 0, "element mismatch"
            )
            require(
                math.isfinite(stat["maximum"]) and 0 <= stat["rms"] <= stat["maximum"],
                "invalid residual",
            )
            totals[key] += count
            worst[key] = max(worst[key], stat["maximum"])
    return {
        "driver": obs["source"],
        "package": obs["version"],
        "torch": obs["torch"],
        "counts": totals,
        "max_abs": worst,
    }


def check(obs, events, source):
    stats = measurements(obs, source)
    ops = sorted(
        (
            x
            for x in events
            if x.get("cat") == "HIPOPS" and x.get("name", "").startswith("void flash_")
        ),
        key=lambda x: int(x["args"]["BeginNs"]),
    )
    require(len(ops) == 4 * len(CASES), "wrong dispatch count")
    require(
        len(
            {
                (x["pid"], x["tid"], x["args"]["devId"], x["args"]["queueId"])
                for x in ops
            }
        )
        == 1,
        "multiple streams",
    )
    launches = []
    for i, (name, _, _, _, _, d, _) in enumerate(CASES):
        half = name == "local"
        names = []
        for op, family in zip(ops[4 * i : 4 * i + 4], FAMILIES, strict=True):
            symbol = op["name"]
            require(
                symbol.startswith("void " + family + "<")
                and op["ph"] == "X"
                and op["args"]["DurationNs"] > 0,
                "wrong dispatch",
            )
            names.append(symbol)
        require(
            ("hytlass::half_t" if half else "hytlass::bfloat16_t") in names[0]
            and f"<{d}," in names[0],
            "wrong forward specialization",
        )
        launches.append({"case": name, "symbols": names})
    return {
        "scope": "aggregate FP64 differential checks and observed launch names only, no ISA proof",
        **stats,
        "dispatch": launches,
    }


def bind_objects(report, objects):
    hits = Counter(name for job in report["dispatch"] for name in job["symbols"])
    require(objects["kernels"].keys() == hits.keys(), "different object inventory")
    functions = {}
    for name, record in objects["kernels"].items():
        require(
            hits[name] == record["calls"] and len(record["variants"]) == 1,
            "ambiguous function body",
        )
        key, body = next(iter(record["variants"].items()))
        require(
            key == body["sha256"] and re.fullmatch("[0-9a-f]{64}", key),
            "wrong function hash",
        )
        require(
            body["modules"]
            and all(
                m["symbol"].startswith("_Z")
                and re.fullmatch("[0-9a-f]{64}", m["module"])
                for m in body["modules"]
            ),
            "missing device module",
        )
        require(
            sum(body["opcodes"].values()) == body["instructions"]
            and 4 * body["instructions"] <= body["bytes"]
            and body["opcodes"].get("s_endpgm", 0) > 0,
            "inconsistent disassembly",
        )
        functions[name] = dict(
            code=key, copies=len(body["modules"]), instructions=body["instructions"]
        )
    return {
        "extension": objects["extension"],
        "symbols": functions,
        "instructions": sum(r["instructions"] for r in functions.values()),
    }


def collect(root):
    logs = (root / "observations.json").read_bytes()
    events = (root / "dispatch.json").read_bytes()
    src = (
        Path(__file__).resolve().parents[1] / "examples/attention/probe.py"
    ).read_bytes()
    report = check(json.loads(logs), json.loads(events)["traceEvents"], src)
    objects = (root / "objects.json").read_bytes()
    report["static"] = bind_objects(report, json.loads(objects))
    report["inputs"] = [sha256(x).hexdigest() for x in (logs, events, objects)]
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=["check", "replay"])
    cli.add_argument("inputs", type=Path)
    cli.add_argument("run", type=Path)
    args = cli.parse_args()
    report = collect(args.inputs)
    files = {"report.json": encode(report)}
    if args.action == "replay":
        compare(args.run, files)
    else:
        args.run.mkdir(parents=True)
        save(args.run, files)
    print(report["counts"], report["max_abs"])


if __name__ == "__main__":
    main()
