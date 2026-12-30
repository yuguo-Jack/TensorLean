"""Check the complete gfx938 scale-layout probe log, separating NV input domains."""

import hashlib
import json
import struct
import subprocess
from collections import Counter
from pathlib import Path

from . import Unsupported


def cases():
    for m in (1, 3, 4, 64, 65, 127, 128):
        for k in (1, 2, 3, 4, 5, 15, 16, 17, 32):
            for pack, transpose in ((0, 1), (1, 1), (1, 0)):
                g = 1 + transpose
                padding = g * (-m % 4) * ((k + 3) // 4 if pack else k) * transpose
                line = (
                    f"pack={pack} transpose={transpose} g={g} m={m} k={k} "
                    f"elements={g * m * k} padding={padding} guards=ok"
                )
                # The driver generates only powers of two in-range for each kernel.
                if not pack:
                    yield line, "transpose", True
                elif transpose:
                    yield line, "transpose_pack", m * k % 4 == 0 or g == 1
                else:
                    yield line, "pack", m % 4 == 0


INDICES = b"word indices pack=4304491824 transpose=4294967296"


def check(data: bytes, *, require_offsets=False):
    rows = data.splitlines()
    has_indices = rows[:1] == [INDICES]
    if has_indices:
        rows = rows[1:]
    elif require_offsets:
        raise Unsupported("missing 64-bit index measurements")
    expected = list(cases())
    if len(rows) != len(expected):
        raise Unsupported("incomplete or duplicate layout results")
    counts = Counter()
    for i, ((line, name, pre), actual) in enumerate(zip(expected, rows), 1):
        if actual != line.encode():
            raise Unsupported(f"unexpected layout result on line {i}")
        counts[name + ("_pre" if pre else "_extra")] += 1
    return {
        "log": hashlib.sha256(data).hexdigest(),
        "cases": len(rows),
        "wide_indices": has_indices,
        "by_input_domain": dict(counts),
        "scope": "complete reference probe log, assuming generated inputs and driver; no ISA or CUDA launch claim",
    }


FIXTURE = Path(__file__).resolve().parents[1] / "tests/layout_grid.json"
DIGEST = "c175fbf05d5a2187cee779dbb593dce9bf12d915635e3f4ffb7548c3eee8d850"


def archived(image=None):
    from . import machine

    raw = FIXTURE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise Unsupported("changed layout symbol capture")
    record = json.loads(raw)
    src = FIXTURE.parents[1] / "examples/layout/layout.hip"
    if (
        hashlib.sha256(src.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        != record["source"]
    ):
        raise Unsupported("layout source drift")
    rows = [INDICES] + [x.encode() for x, _, _ in cases()]
    log = b"\n".join(rows) + b"\n"
    if hashlib.sha256(log).hexdigest() != record["log"]:
        raise Unsupported("layout probe output drift")
    result = check(log)
    symbols = []
    for name, chunks in record["symbols"].items():
        code = bytes.fromhex("".join(chunks))
        if image is not None and machine.body(image, name) != code:
            raise Unsupported("different compiled tensor instructions for " + name)
        symbols.append([v for v, in struct.iter_unpack("<I", code)])
    return result, symbols


def source(symbols):
    header = [
        "import Hcu.Check.LayoutISA",
        "open Hcu.Layout.ISA",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 6000000",
    ]
    for i, ws in enumerate(symbols):
        if not all(type(w) is int and 0 <= w < 2**32 for w in ws):
            raise Unsupported("invalid layout word")
        header.append(f"def program{i} : Array Nat := #{ws}")
    return "\n".join(header) + """
def accepted := check program0 1 && check program1 4 && check program2 4
def Claim := Verified program0 1 ∧ Verified program1 4 ∧ Verified program2 4
theorem sound (ok : accepted = true) : Claim := by
  simp only [accepted,Bool.and_eq_true] at ok
  exact ⟨certify ok.1.1,certify ok.1.2,certify ok.2⟩
#print axioms sound
theorem result : Claim := sound (by native_decide)
#print axioms result
"""


def verify(image=None):
    from . import machine

    result, bodies = archived(image)
    src = source(bodies)
    proc = subprocess.run(
        machine.backend(),
        input=src,
        capture_output=True,
        cwd=machine.ROOT,
        encoding="utf8",
        timeout=120,
    )
    if proc.returncode:
        raise Unsupported("layout proof failure: " + (proc.stdout + proc.stderr)[:440])
    clean, closed = machine.dependencies(proc.stdout)
    result.update(
        proof=hashlib.sha256(src.encode()).hexdigest(),
        fixture=DIGEST,
        words=list(map(len, bodies)),
        soundness_axioms=clean,
        closed_instance_axioms=closed,
        scope="Three reference functions, acyclic control assuming completion, scalar global word widths, independent source-level address proof. No instruction-level address equivalence.",
    )
    return result


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", nargs="?", type=Path)
    cli.add_argument("--image", type=Path)
    args = cli.parse_args()
    result = verify(args.image.read_bytes() if args.image else None)
    if args.log:
        live = check(args.log.read_bytes(), require_offsets=True)
        result["observed_log"] = live["log"]
    print(json.dumps(result, indent=2))
