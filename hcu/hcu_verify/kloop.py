"""Project the natural K loop of the four-wave prefetch specialization."""

from .capture import one, require


def paths_to_compute(edges, start=0x9C0, join=0xB98):
    """Count graph paths, including infeasible combinations, with no bypass."""
    counts = {join: 1}
    for pc in sorted((p for p in edges if start <= p < join), reverse=True):
        require(
            edges[pc] and all(q in counts for q in edges[pc]),
            f"prefetch escape at {pc:#x}",
        )
        counts[pc] = sum(counts[q] for q in edges[pc])
    require(start in counts, "missing prefetch")
    return counts[start]


def innermost(loops):
    # Persistent-grid and expert loops contain the same MMACs. Select by
    # strict containment rather than instruction count or traversal order.
    candidates = [x for x in loops if x["mmac"] == 128]
    return one(
        (
            x
            for x in candidates
            if not any(set(y["blocks"]) < set(x["blocks"]) for y in candidates)
        ),
        "innermost K loop",
    )


def project(info, rows, first, end):
    loop = innermost(info["loops"])
    head, latch = loop["head"], loop["latch"]
    require(
        (head, latch, first, end, loop["barriers"]) == (0x9B0, 0x9AC, 0xBB8, 0x1224, 1),
        "unsupported loop placement or barrier count",
    )
    edges = info["blocks"]
    for pc, expected in (
        (0x6CC, [head]),  # preheader
        (0x940, [head, 0x1238]),  # update with EXEC check
        (head, [0x9C0, 0xB98]),  # prefetch or drain
        (0xB98, [0x1230, 0x940]),  # compute then exit or update
    ):
        require(edges.get(pc) == expected, f"wrong loop successors at {pc:#x}")
    paths = paths_to_compute(edges)
    require(
        set(loop["blocks"]) == {pc for pc in edges if 0x940 <= pc <= 0xB98},
        "unexpected K loop membership",
    )
    for pc in (
        0x7F0,
        0x824,
        0x838,
        0x93C,
        0x940,
        0x98C,
        0x994,
        0x9A4,
        0x9AC,
        0x9B0,
        0x9BC,
        0x9C8,
        0x9D0,
        0xB9C,
        0xCC4,
        0x1224,
        0x122C,
    ):
        require(pc in rows, f"missing control instruction at {pc:#x}")
    require(len(rows[0x994].words) == 2, "missing literal loop step")
    step = rows[0x994].words[1]
    require(step == 128, "unsupported K step")
    prefix = [w for pc, row in rows.items() if pc < 0x1230 for w in row.words]
    require(len(prefix) * 4 == 0x1230, "loop extent")
    return prefix, {
        "head": head,
        "latch": latch,
        "prefetch_cfg_paths": paths,
        "step": step,
        "initial_current": 0,
        "initial_next": step,
        "slot_bytes": 1 << 14,
        "guard": "s72 < s27 (signed)",
        "trips": "K / 128 for positive full tiles only",
        "scope": "projected control words, conditional two-slot ordering and ideal prefix sums",
    }


def source(prefix, ins):
    return f"""import Hcu.Check.MaskedLoop
open Hcu.Masked
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
def program : List Nat := {prefix}
def instructions : List (List Nat) := {ins}
theorem result : Loop.Certified program instructions :=
  Loop.certify (by decide +kernel) (by decide +kernel)
    (Hcu.Masked.certify (by decide +kernel) (by decide +kernel))
#print axioms result
"""
