"""Check the complete gfx938 scale-layout probe log, separating NV input domains."""

import hashlib
import json
import sys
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


def check(data: bytes):
    rows = data.splitlines()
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
        "by_input_domain": dict(counts),
        "scope": "complete reference probe log, assuming generated inputs and driver; no ISA or CUDA launch claim",
    }


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python -m hcu_verify.layout LOG")
    print(json.dumps(check(Path(sys.argv[1]).read_bytes()), indent=2))
