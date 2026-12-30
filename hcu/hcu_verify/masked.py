"""Independently check the direct-launch logs, matrix dimensions and slice binding."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from .evidence import insist
from .pipeline import compare, encode, save, Invalid
from .reduction import verify

CASES = (
    (64, 256, 128, 0, 64),
    (65, 256, 128, 1, 65),
    (64, 512, 256, 63, 32),
    (128, 256, 384, 128, 0),
    (129, 512, 640, 129, 67),
    (96, 256, 4096, 79, 17),
    (127, 512, 256, 127, 113),
    (191, 256, 512, 159, 190),
)


def check_run(log, digest, entry, ids, expected_grid=128):
    lines = log.splitlines()
    insist(len(lines) == len(ids) + 3, "wrong number of launch records")
    insist(lines[0].split() == [digest, "kernel.co"], "module hash mismatch")
    probe = lines[1].split()
    insist(
        len(probe) == 2
        and probe[1] == "probe"
        and re.fullmatch("[0-9a-f]{64}", probe[0]),
        "missing probe identity",
    )
    launch = re.fullmatch(
        r"entry=(\S+) grid=([1-9]\d*) block=256 dynamic_lds=32768", lines[2]
    )
    insist(launch and launch[1] == entry, "wrong entry or launch geometry")
    insist(
        int(launch[2]) == expected_grid
        and (expected_grid == 1 if tuple(ids) == (6, 7) else expected_grid % 2 == 0),
        "unexpected grid",
    )
    result = []
    for case, line in zip(ids, lines[3:]):
        m, n, k, left, right = CASES[case]
        active = (left + right) * n
        inactive = 2 * m * n - active
        # Count the tail of the final active block for each expert.
        padded = sum(min(m - v, (-v) % 64) for v in (left, right)) * n
        want = (
            f"case={case} E=2 M={m} N={n} K={k} rows={left},{right} "
            f"active={active} masked={inactive} padding={padded} "
            f"inactive_changed={padded} bad=0 inputs=ok guards=ok"
        )
        insist(want == line, f"case {case} inconsistent, expected {want}")
        result.append(
            {
                "case": case,
                "M": m,
                "N": n,
                "K": k,
                "trips": k // 128,
                "valid": [left, right],
                "active": active,
                "padding_zeroed": padded,
                "preserved": inactive - padded,
            }
        )
    return probe[0], int(launch[2]), result


def observed(
    image, asm, entry, base, holdout, directory, replay=False, *, expected_grid=128
):
    digest = sha256(image).hexdigest()
    a, g, first = check_run(base, digest, entry, range(4), expected_grid)
    b, h, last = check_run(holdout, digest, entry, range(4, 6), expected_grid)
    insist(a == b and g == h, "probe or grid changed after calibration")
    if not replay and directory.exists():
        raise Invalid("use replay or a new directory")
    proof = verify(directory / "slice", image, asm, entry, replay=replay, loop=True)
    results = first + last
    report = {
        "scope": "direct-module observations, no business-dispatch or whole-program proof",
        "object": digest,
        "entry": entry,
        "grid": g,
        "probe": a,
        "loop_proof": proof["proof_sha256"],
        "loop": proof["loop"],
        "cases": results,
        "all_inactive_preserved": all(not x["padding_zeroed"] for x in results),
        "sum": {
            k: sum(x[k] for x in results)
            for k in ("active", "padding_zeroed", "preserved")
        },
    }
    artifacts = {
        "observations.json": encode(report),
        "base.txt": base.encode(),
        "holdout.txt": holdout.encode(),
    }
    if replay:
        compare(directory, artifacts)
    else:
        save(directory, artifacts)
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("check", "replay"))
    for item in ("image", "assembly", "base", "holdout", "run"):
        cli.add_argument(item, type=Path)
    cli.add_argument("--entry", required=True)
    cli.add_argument(
        "--expected-grid", type=int, default=128, help="twice the target CU count"
    )
    args = cli.parse_args()
    report = observed(
        args.image.read_bytes(),
        args.assembly.read_text(),
        args.entry,
        args.base.read_text(),
        args.holdout.read_text(),
        args.run,
        replay=args.action == "replay",
        expected_grid=args.expected_grid,
    )
    print(json.dumps(report, indent=2))
