"""Probe FP32 rounding hypotheses in the public masked kernel, not just one MMAC."""

from collections import Counter
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import struct

from .numerics import fp32, bits

ROOT = Path(__file__).resolve().parents[1]
PROBE = ROOT / "examples/masked/round_probe.py"
ARCHIVE = ROOT / "tests/deepgemm/rounds.json"
E, M, N, K = 2, 129, 512, 640


def logical(t):
    return 32 * (t // 32) + 8 * (t % 16 // 4) + 4 * (t % 32 // 16) + t % 4


def vectors():
    # Inputs in physical MMAC order. Cross the
    # half, instruction and K-loop boundaries with a nonzero carry-in.
    triples = [
        (0, 1, 8),
        (0, 7, 8),
        (0, 8, 15),
        (0, 16, 17),
        (0, 16, 24),
        (0, 24, 25),
        (0, 120, 128),
        (0, 128, 639),
    ]
    perm = list(permutations(range(3)))
    for j in range(E * N):
        x = [0.0] * K
        p = 20 + (j // 2) % 8
        small = (-1 if j % 2 else 1) * 2.0**-p
        if j < 768:
            for index, a in zip(triples[j // 96], perm[(j // 16) % 6]):
                x[index] = (1.0, small, -1.0)[a]
        else:
            # Stress successive cancellations: exact sums lie on a
            # 2^-27 grid and their magnitude is <= 640, so binary64 suffices.
            for i in range(K // 16):
                x[16 * i] = 1.0
                x[16 * i + 1 + (j // 16 + i) % 7] = small
                x[16 * i + 8 + (i * 5 + j // 16) % 8] = -1.0
        yield x


def bf16_bits(x):
    u = bits(x)
    return (u + 32767 + ((u >> 16) & 1)) >> 16


def decode(u):
    return struct.unpack("<f", struct.pack("<I", u << 16))[0]


def predictions(x):
    # No underflow, overflow or exceptional inputs in this family.
    def fold(n):
        c = 0.0
        for i in range(0, K, n):
            c = fp32(c + sum(x[i : i + n]))
        return bf16_bits(c)

    independent = 0.0
    post = 0.0
    for i in range(0, K, 16):
        lo = sum(x[i : i + 8])
        hi = sum(x[i + 8 : i + 16])
        independent = fp32(independent + fp32(fp32(lo) + fp32(hi)))
        post = fp32(post + fp32(lo + hi))
    return {
        "1": fold(1),
        "8": fold(8),
        "16": fold(16),
        "two_halves_then_c": bf16_bits(independent),
        "sixteen_then_c": bf16_bits(post),
        "single": bf16_bits(sum(x)),
    }


def check(meta):
    fixture = json.loads((ROOT / "tests/deepgemm/launches.json").read_bytes())
    if (
        meta.get("ext") != fixture["ext"]
        or meta.get("probe") != sha256(PROBE.read_bytes()).hexdigest()
        or meta.get("vectors") != sha256(Path(__file__).read_bytes()).hexdigest()
        or meta.get("shape") != [E, M, N, K]
        or meta.get("modes") != [2001, 2002]
        or meta.get("checked") != [100352, 31232, 512]
    ):
        raise ValueError("rounding probe or target mismatch")
    data = bytes.fromhex(meta["words"])
    if len(data) != 2 * E * N:
        raise ValueError("incomplete result")
    seen = Counter()
    examples = {}
    for j, (x, (u,)) in enumerate(
        zip(vectors(), struct.iter_unpack("<H", data), strict=True)
    ):
        if u & 0x7F80 == 0x7F80:
            raise ValueError("nonfinite cancellation result")
        for name, expected in predictions(x).items():
            seen[name] += u != expected
            if u != expected and name not in examples:
                examples[name] = [j, f"{u:04x}", f"{expected:04x}"]
    return dict(
        mismatches=dict(seen),
        first=examples,
        columns=E * N,
        scope="finite power-of-two inputs; both forced modes, all valid rows, shared raw result",
    )


if __name__ == "__main__":
    import sys

    src = Path(sys.argv[1]) if len(sys.argv) > 1 else ARCHIVE
    print(json.dumps(check(json.loads(src.read_bytes())), indent=2))
