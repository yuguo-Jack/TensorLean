"""Reject missing wait states in the *specific* gfx938 basis probe.

This is a compiler regression check on disassembly, not a general hazard
detector. Reject unfamiliar schedules instead of assuming they are safe.
"""
import re
import sys
from pathlib import Path

MMAC = (0xffd40000, 0x04020d04)
NOP = (0xbf800000,)


def inspect(assembly, precision="bf16"):
    wanted = {"bf16": MMAC, "f16": (0xffd00000, 0x04020d04)}[precision]
    in_basis = False
    instructions = []
    for line in assembly.splitlines():
        if re.match(r"^\s*[\da-fA-F]+ <[^>]+>:", line):
            in_basis = line.strip().endswith("<basis>:")
            continue
        if not in_basis or not line.strip():
            continue
        match = re.search(r"//\s*([\da-fA-F]+):\s+([\da-fA-F ]+)", line)
        if not match:
            raise ValueError("unrecognized disassembly row")
        addr = int(match[1], 16)
        words = tuple(int(w, 16) for w in match[2].split())
        if not words or len(words) > 2:
            raise ValueError(f"unexpected instruction width at {addr:#x}")
        if instructions:
            prev, raw = instructions[-1]
            if addr != prev + len(raw)*4:
                raise ValueError(f"gap in disassembly at {addr:#x}")
        instructions.append((addr, words))
    hits = [i for i, (_, words) in enumerate(instructions) if words == wanted]
    if len(hits) != 1:
        raise ValueError(f"expected one known {precision} MMAC operand form")
    pos = hits[0]
    pc = instructions[pos][0] - instructions[0][0]
    gap = 0
    while pos > 0 and instructions[pos-1][1] == NOP:
        gap += 1
        pos -= 1
    if gap < 2:
        raise ValueError(f"basis+{pc:#x}: expected two explicit s_nop 0 before MMAC, found {gap}")
    return pc, gap


if __name__ == "__main__":
    precision = sys.argv[2] if len(sys.argv)>2 else "bf16"
    pc, gap = inspect(Path(sys.argv[1]).read_text(encoding="utf8"), precision)
    print(f"basis+{pc:#x}: {gap} explicit wait states before {precision} MMAC")
