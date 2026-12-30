"""Bind and check the linear register-dependency slice of one masked K tile."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from . import kloop
from .capture import require
from .flow import parse
from .pipeline import check_lean, save, compare, encode, Invalid
from .survey import survey


def extract(image, asm, entry):
    info = survey(image, asm, entry)
    _, rows = parse(asm, entry, limit=65536)
    starts = [pc for pc, r in rows.items() if r.words[0] == 0xE05C1000]
    ends = [pc for pc, r in rows.items() if r.words[0] // 256 == 0xFFD400]
    require(
        len(starts) == 16 and len(ends) == 128 and max(starts) < min(ends),
        "expected a single 16-load, 128-MMAC region",
    )
    first, last = min(starts), max(ends)
    require(
        not any(first < int(pc) <= last for pc in info["blocks"]),
        "interior control-flow entry",
    )
    selected = [list(r.words) for pc, r in rows.items() if first <= pc <= last]
    return info, first, last + 8, selected, rows


def source(ins):
    # ins is obtained from validated little-endian words, never from proof text.
    flat = [word for group in ins for word in group]
    return f"""import Hcu.Reconstruct.Masked
open Hcu.Reduction
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def instructions : List (List Nat) := {ins}
def bytesAsWords : List Nat := {flat}
theorem result : Hcu.Masked.Slice bytesAsWords instructions :=
  Hcu.Masked.certify (by decide +kernel) (by decide +kernel)
#print axioms result
"""


def verify(directory, image, asm, entry, *, replay=False, loop=False):
    info, first, end, ins, rows = extract(image, asm, entry)
    if loop:
        prefix, projected = kloop.project(info, rows, first, end)
        proof = kloop.source(prefix, ins)
    else:
        proof = source(ins)
    files = {"survey.json": encode(info), "Slice.lean": proof.encode()}
    if replay:
        compare(directory, files)
    elif directory.exists():
        raise Invalid("use replay or a new directory")
    axioms = check_lean(proof)
    report = {
        "object": info["sha256"],
        "status": "conditional_register_slice",
        "entry": entry,
        "start": first,
        "end_exclusive": end,
        "axioms": axioms,
        "proof_sha256": sha256(files["Slice.lean"]).hexdigest(),
        "requires": [
            "arrival with complete wave and correct address inputs",
            "unfinished B loads form an issue-order suffix",
            "VM count bounds outstanding B requests, LGKM zero retires LDS reads",
        ],
        "open": info["open"],
    }
    if loop:
        report["status"] = "conditional_k_loop"
        report["loop"] = projected
        report["requires"].extend(
            [
                "0 < K = 128*n < 2^31, s27 = K",
                "unprojected instructions preserve the tracked registers and saved branch mask",
                "prefetch paths reconverge with full EXEC",
                "valid LDS schedule per word and latest visible write, no other writers",
                "correct input fragments for every tile, ideal arithmetic only",
            ]
        )
    files["report.json"] = encode(report)
    if replay:
        compare(directory, files)
    else:
        directory.mkdir(parents=True)
        save(directory, files)
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=["check", "replay"])
    cli.add_argument("image", type=Path)
    cli.add_argument("assembly", type=Path)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--entry", required=True)
    cli.add_argument(
        "--loop", action="store_true", help="also check the projected K loop"
    )
    args = cli.parse_args()
    print(
        json.dumps(
            verify(
                args.directory,
                args.image.read_bytes(),
                args.assembly.read_text(),
                args.entry,
                replay=args.action == "replay",
                loop=args.loop,
            ),
            indent=2,
        )
    )
