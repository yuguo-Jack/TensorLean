"""Entry-to-exit address and term replay plus a Lean proof over compressed jobs."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from . import machine
from .capture import require
from .masked import CASES, check_run
from .pipeline import encode, check_lean, save, compare
from .reduction import extract, verify
from .wave import Group, compile_rows, OBJECT, TEXT


def grid_source(case, grid, tiles, phases):
    m, n, k, v, w = case
    return f"""import Hcu.Check.Epoch
open Hcu.Masked.Grid
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
def shape : Shape := ⟨{m}, {n // 256}, {k // 128}, {v}, {w}, {grid}⟩
def jobs : List Tile := {tiles}
def epochs : List Hcu.Masked.Epoch.Phase := {phases}
theorem result : Hcu.Masked.Epoch.Launch shape jobs epochs :=
  Hcu.Masked.Epoch.launch (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms result
"""


def joint_source(image, asm, entry, launches):
    _, _, _, ins, rows = extract(image, asm, entry)
    words = [w for row in rows.values() for w in row.words]
    source = f"""import Hcu.Check.Epoch
import Hcu.Check.SmallDot
import Hcu.Check.Writeback
import Hcu.Gfx.Decode
open Hcu.Masked Hcu.Masked.Grid
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
def program : List Nat := {words}
def instructions : List (List Nat) := {ins}
theorem loop : Loop.Certified program instructions :=
  Loop.certify (by decide +kernel) (by decide +kernel)
    (Hcu.Masked.certify (by decide +kernel) (by decide +kernel))
"""
    claims = [
        "Hcu.Gfx.Parsed 1295 program",
        "Loop.Certified program instructions",
        "Epoch.fences program = true",
        "(Store.Correct program false ∧ Writeback.Linked program false ∧ Writeback.Covers program false)",
        "program[0x1d98/4]? = some 0xbf810000",
    ]
    proofs = [
        "Hcu.Gfx.parseSound (by decide +kernel)",
        "loop",
        "by decide +kernel",
        "Writeback.certify (by decide +kernel)",
        "by decide +kernel",
    ]
    for i, launch in enumerate(launches):
        m, n, k, left, right = launch["shape"]
        source += f"""def s{i} : Shape := ⟨{m},{n // 256},{k // 128},{left},{right},{launch["grid"]}⟩
def jobs{i} : List Tile := {launch["tiles"]}
def phases{i} : List Epoch.Phase := {launch["phases"]}
theorem launch{i} : Epoch.Launch s{i} jobs{i} phases{i} :=
  Epoch.launch (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
        claims.append(f"Epoch.Linked program s{i} jobs{i} phases{i}")
        proofs.append(f"Epoch.link loop launch{i}")
        claims.append(f"SmallDot.Exact s{i} jobs{i}")
        proofs.append(f"SmallDot.exactDot launch{i}.1.1.1 (by decide +kernel)")
    return (
        source
        + "theorem result : "
        + " ∧\n    ".join(claims)
        + " :=\n  ⟨"
        + ", ".join(proofs)
        + "⟩\n#print axioms result\n"
    )


def trace(code, case, grid, *, barriers=(0x598, 0x944, 0x1A4)):
    start_pc, step_pc, final_pc = barriers
    m, n, k, left, right = case
    require(
        n in (256, 512)
        and 0 < k <= 4096
        and k % 128 == 0
        and 0 <= left <= m
        and 0 <= right <= m
        and 0 < m <= 256
        and 0 < grid <= 128,
        "unsupported shape",
    )
    outputs, pcs, edges = set(), set(), set()
    jobs = []
    phases = []
    totals = Counter()
    for bid in range(grid):
        group = Group(case, bid, grid, outputs, final_pc)
        group.execute(code)
        pcs.update(group.pcs)
        edges.update(group.edges)
        totals.update(group.stats)
        jobs.extend(group.tiles)
        if group.tiles and not phases:
            phases = group.epochs[: k // 128 + 1]
        require(group.epochs == phases * len(group.tiles), "LDS phase disagreement")
        require(
            group.fences
            == ([start_pc] + [step_pc] * (k // 128 - 1) + [final_pc])
            * len(group.tiles),
            "barrier generations",
        )
    active = n * (left + right)
    span = sum(min(m, 64 * ((v + 63) // 64)) for v in (left, right)) * n
    require(
        len(outputs) * 8 == span
        and totals["active"] == active
        and totals["zero"] == span - active,
        "incomplete writeback",
    )
    require(totals["mmac"] == len(jobs) * 4 * k, "MMAC issue count")
    return {
        "shape": list(case),
        "grid": grid,
        "stats": dict(totals),
        "untouched": 2 * m * n - span,
        "tiles": jobs,
        "phases": phases,
        "pcs": sorted(pcs),
        "edges": sorted(edges),
    }


ENTRY = "_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii"


def run(image, asm, entry, logs, directory, replay=False, *, archived=False):
    code, info = compile_rows(image, asm, entry, archived=archived)
    require(replay or not directory.exists(), "new output directory required")
    records = [
        check_run(log, OBJECT, entry, ids, grid)
        for log, ids, grid in zip(
            logs, [range(4), range(4, 6), range(6, 8)], [128, 128, 1], strict=True
        )
    ]
    require(len({row[0] for row in records}) == 1, "driver changed")
    loop = verify(directory / "slice", image, asm, entry, replay=replay, loop=True)
    files = {
        f"{name}.txt": log.encode()
        for name, log in zip(("base", "holdout", "persistent"), logs)
    }
    covered = set()
    summary = []
    launches = []
    for idx, case in enumerate(CASES):
        grid = 128 if idx < 6 else 1
        result = trace(code, case, grid)
        launches.append(result)
        source = grid_source(case, grid, result["tiles"], result["phases"])
        axioms = check_lean(source)
        files[f"Grid{idx}.lean"] = source.encode()
        files[f"Trace{idx}.json"] = encode(result)
        covered.update(result["pcs"])
        summary.append(
            {
                "case": idx,
                "grid": grid,
                "jobs": len(result["tiles"]),
                "proof": sha256(source.encode()).hexdigest(),
                "axioms": axioms,
                "untouched": result["untouched"],
                **result["stats"],
            }
        )
        print("case", idx, "checked", len(result["pcs"]), "PCs", flush=True)
    combined = joint_source(image, asm, entry, launches)
    deps = check_lean(combined)
    files["Whole.lean"] = combined.encode()
    files["Machine.lean"], execution = machine.certify(image, entry, launches, False)
    report = {
        "execution": execution,
        "joint_proof": sha256(files["Whole.lean"]).hexdigest(),
        "joint_axioms": deps,
        "epochs": sum(len(r["phases"]) * len(r["tiles"]) for r in launches),
        "status": "full_trace_conditional_grid",
        "scope": "eight concrete shapes, four full waves, ideal product terms plus symbolic BF16 epilogue",
        "object": info["sha256"],
        "measured_object": OBJECT,
        "archived_without_comment": archived,
        "operand_text": TEXT,
        "entry": entry,
        "probe": records[0][0],
        "loop_proof": loop["proof_sha256"],
        "cases": summary,
        "visited": len(covered),
        "unvisited": [hex(p) for p in sorted(code.keys() - covered)],
        "requires": loop["requires"]
        + [
            "auxiliary trace statistics trust Python projection; Machine.lean derives jobs independently from ELF words",
            "representative aligned virtual bases and kernarg ABI including gridDim.x at byte 64",
            "descriptor interpretation and direct-to-LDS mapping m0 + 16*lane",
            "publication of preceding DS stores at workgroup barrier even without lgkmcnt(0)",
            "host synchronization commits disjoint global stores",
            "standalone store lemmas assume register inputs; Machine.lean computes them in its abstract ISA",
            "for the small-integer corollary every product and tree node preserves integers with magnitude <= 36864",
            "the trace verifies term provenance, not arbitrary floating-point roundoff or runtime dispatch",
        ],
    }
    files["report.json"] = encode(report)
    if replay:
        compare(directory, files)
    else:
        save(directory, files)
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=["check", "replay"])
    cli.add_argument("inputs", type=Path)
    cli.add_argument("run", type=Path)
    cli.add_argument("--entry", default=ENTRY)
    args = cli.parse_args()
    d = args.inputs
    report = run(
        (d / "kernel.co").read_bytes(),
        (d / "kernel.asm").read_text(),
        args.entry,
        [(d / f"{name}.txt").read_text() for name in ("base", "holdout", "persistent")],
        args.run,
        replay=args.action == "replay",
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
