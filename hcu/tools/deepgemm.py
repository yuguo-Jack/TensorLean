"""Reproduce the fixed gfx938 whole-trace experiment with or without hardware."""

import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import subprocess
import sys
import tempfile

from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from hcu_verify.capture import require  # noqa: E402
from hcu_verify.whole import ENTRY, run  # noqa: E402
from hcu_verify.wave import ARCHIVE, OBJECT  # noqa: E402

FIXTURE = ROOT / "tests/deepgemm"


def archived():
    data = bytes.fromhex((FIXTURE / "kernel.hex").read_text(encoding="ascii"))
    require(sha256(data).hexdigest() == ARCHIVE, "archive drift")
    return data


def redact(original):
    require(sha256(original).hexdigest() == OBJECT, "device object drift")
    comment = ELFFile(BytesIO(original)).get_section_by_name(".comment")
    require(comment and not comment["sh_flags"] & 2, "allocated or missing comment")
    offset, size = comment["sh_offset"], comment["sh_size"]
    return original[:offset] + bytes(size) + original[offset + size :]


def compare(inputs):
    require(
        redact((inputs / "kernel.co").read_bytes()) == archived(), "archive mismatch"
    )
    require(
        (inputs / "kernel.asm").read_text() == (FIXTURE / "kernel.asm").read_text(),
        "different DTK text",
    )
    print("Original device object and disassembly match the published fixture.")


def reproduce(target, inputs=None):
    offline = inputs is None
    d = FIXTURE if offline else inputs
    if not offline:
        compare(inputs)
    data = archived() if offline else (d / "kernel.co").read_bytes()
    text = (d / "kernel.asm").read_text()
    logs = [(d / (k + ".txt")).read_text() for k in ("base", "holdout", "persistent")]
    for replay in (False, True):
        report = run(data, text, ENTRY, logs, target, replay=replay, archived=offline)
        if not replay:
            initial = report
        else:
            require(report == initial, "inconsistent replay")
    print(
        "PASS",
        report["epochs"],
        "phases, Lean proof",
        report["joint_proof"],
        target / "report.json",
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("offline", "compare", "collected"))
    parser.add_argument("--out", type=Path, help="new directory to write")
    parser.add_argument("--inputs", type=Path)
    args = parser.parse_args()
    if (args.action == "offline") != (args.inputs is None):
        parser.error(
            "supply --inputs only for compare and collected, required for both"
        )
    if args.action == "compare":
        compare(args.inputs)
    else:
        subprocess.run(["lake", "build", "Hcu"], cwd=ROOT, check=True)
        target = args.out
        if target is None:
            parent = ROOT / "hygon_tmp"
            parent.mkdir(exist_ok=True)
            target = Path(tempfile.mkdtemp(dir=parent, prefix="deepgemm-")) / "trace"
        reproduce(target, args.inputs)
