"""Full 4-expert BF16 masked replays on the shapes of #492 and #514."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess

from . import dispatch, machine
from .capture import require
from .wave import OBJECT

TEXT = "906f48547a2f526b40c7aa867c9aa081bbfc24b4439ee131dbfa68a1a8502212"


def observation(data):
    lines = data.decode("ascii").splitlines()
    require(len(lines) == 5 and lines[0] == OBJECT + "  kernel.co", "wrong object")
    require(re.fullmatch("[0-9a-f]{64}  probe", lines[1]), "missing probe digest")
    require(
        lines[2] == f"entry={dispatch.ENTRY} grid=128 block=256 dynamic_lds=32768",
        "wrong launch",
    )
    for row, n, bits in zip(lines[3:], (0, 200), ("7fc1", "4600")):
        require(
            row == f"rows=200,{n},0,0 cells=3276800 D[1,0,0]={bits} "
            "bad=0 inactive_changed=0 inputs=ok guards=ok",
            "spill observation mismatch",
        )
    return sha256(data).hexdigest()


def source(image, two):
    data = machine.body(image, dispatch.ENTRY)
    require(sha256(data).hexdigest() == TEXT, "unexpected prefetch symbol")
    words = [x for (x,) in struct.iter_unpack("<I", data)]
    flag = str(two).lower()
    return f"""import Hcu.Gfx.Spill
open Hcu.Gfx.Spill
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
def program : List Nat := {words}
theorem sound (ok : accepted program {flag} = true) : Protected program {flag} :=
  protect ok
#print axioms sound
theorem result : Protected program {flag} := sound (by native_decide)
#print axioms result
"""


def replay(cmd, image, two, out):
    src = source(image, two)
    tag = "writers" if two else "untouched"
    (out / (tag + ".lean")).write_bytes(src.encode())
    run = subprocess.run(
        cmd, input=src, capture_output=True, cwd=machine.ROOT, encoding="utf8", timeout=7200
    )
    require(not run.returncode, (run.stdout + run.stderr)[-1200:])
    machine.dependencies(run.stdout)
    (out / (tag + ".txt")).write_bytes(run.stdout.encode())
    print("PASS", tag, sha256(src.encode()).hexdigest(), flush=True)


def archived(out):
    image = bytes.fromhex((dispatch.DATA / "kernel.hex").read_text())
    digest = observation((dispatch.DATA / "spill.txt").read_bytes())
    out.mkdir(parents=True)
    cmd = machine.backend()
    for two in (False, True):
        replay(cmd, image, two, out)
    return {
        "symbol_sha256": TEXT,
        "observations_sha256": digest,
        "instances": {
            p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob("*.lean"))
        },
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--image", type=Path, help="optional local code object")
    cli.add_argument("--case", choices=["untouched", "writers", "both"], default="both")
    args = cli.parse_args()
    image = (
        args.image.read_bytes()
        if args.image
        else bytes.fromhex((dispatch.DATA / "kernel.hex").read_text())
    )
    args.out.mkdir(parents=True)
    cmd = machine.backend()
    if args.case != "writers":
        replay(cmd, image, False, args.out)
    if args.case != "untouched":
        replay(cmd, image, True, args.out)


if __name__ == "__main__":
    main()
