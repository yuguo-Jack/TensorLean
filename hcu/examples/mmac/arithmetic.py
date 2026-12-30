"""Differential gfx938 BF16 MMAC experiment, no host floating point.

For each wave the order of inputs is the physical K order. Every finite
BF16 product and accumulator is an integral multiple of 2**-266.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import struct
import json

ONE = 0x3F80
ROW = struct.Struct("<32HII")
ROOT = Path(__file__).resolve().parents[2]


def edge_cases():
    # Positive exact midpoint followed by a sticky bit at distance p.
    # p > 126 uses a product of two normal powers of two.
    for p in range(25, 151):
        for start in (0, 8):
            for seed in (0, 1):
                for tiny_sign in (0, 0x8000):
                    for mode in ("tie", "cancel", "seed_tie", "seed_cancel"):
                        a, b = [0] * 16, [ONE] * 16
                        c = 0
                        if mode.startswith("seed"):
                            c = 0x3F800000 + seed
                        else:
                            a[start] = ONE
                            if seed:
                                a[start + 3] = (127 - 23) << 7
                        a[start + 1] = (
                            0xBF80 if mode.endswith("cancel") else ((127 - 24) << 7)
                        )
                        a[start + 2] = tiny_sign | ((127 - p // 2) << 7)
                        b[start + 2] = (127 - (p - p // 2)) << 7
                        yield mode, a, b, c


def alignment_cases():
    # Isolate the low part of the aligned sum. Vary the leading product
    # exponent, mantissa normalization, number and sign of small addends.
    for exp in (-18, 0, 19):
        for m, n in ((0, 0), (72, 64), (127, 127)):
            for p in (46, 47, 48, 49, 50, 60, 110):
                for frac in (0, 1, 64, 127):
                    for count in range(1, 7):
                        for alt in (False, True):
                            a, b = [0] * 16, [ONE] * 16
                            a[0] = (127 + exp) * 128 + m
                            a[1] = 0x8000 | a[0]
                            b[0] = b[1] = ONE + n
                            for i in range(count):
                                a[2 + i] = ((127 + exp - p // 2) * 128 + frac) | (
                                    0x8000 if alt and i % 2 else 0
                                )
                                b[2 + i] = (127 - p + p // 2) * 128
                            yield "align", a, b, 0
    # Exact halfway values with a positive and a negative sticky bit,
    # including the case of different signs and different exponents.
    for p in (49, 50, 55, 60, 70, 90, 110):
        for q in (49, 50, 55, 60, 70, 90, 110):
            for x in range(1, 6):
                for y in range(1, 7 - x):
                    for s in (0, 1):
                        a = (
                            [ONE, 103 << 7]
                            + [(127 - p) << 7] * x
                            + [(255 - q) << 7] * y
                        )
                        yield "sticky", a + [0] * (16 - len(a)), [
                            ONE
                        ] * 16, s * 0x34000000


def cases():
    def sparse(xs):
        return [xs.get(i, 0) for i in range(16)]

    ones = [ONE] * 16
    for positions in [(0, 1, 2), (0, 3, 4), (0, 7, 8), (7, 8, 15), (8, 9, 15)]:
        for p in range(20, 43):
            for triple in permutations([ONE, ONE | 0x8000, (127 - p) << 7]):
                yield "cancel", sparse(dict(zip(positions, triple))), ones, 0
    for p in range(20, 43):
        for i in range(16):
            for sign in (0, 0x8000):
                yield "seed", sparse({i: sign | ((127 - p) << 7)}), ones, 0x3F800000 + (
                    p & 1
                )
    for i in (0, 7, 8, 15):
        for v in (1, 2, 63, 64, 65, 126, 127, 128, 129, 255):
            for scale in (-16, -8, -1, 0, 1, 8, 64, 126):
                yield "tiny", sparse({i: v}), sparse({i: (127 + scale) << 7}), 0
    for seed in (1, 0x7FFFFF, 0x800000, 0x80000001, 0x807FFFFF):
        yield "tiny_seed", [0] * 16, ones, seed
    # A small exponent spread followed by a much wider normal range.
    state = 17431

    def word(span):
        nonlocal state
        state = (1664525 * state + 1013904223) % 2**32
        return (state >> 16 & 0x807F) | (
            (127 + (state >> 8) % (2 * span + 1) - span) << 7
        )

    for name, spread in (("narrow", 4), ("mixed", 24), ("wide", 54)):
        for _ in range(1024):
            a, b = [[word(spread) for _ in range(16)] for _ in range(2)]
            yield name, a, b, word(spread) << 16

    yield from edge_cases()
    yield from alignment_cases()


def vectors():
    return b"".join(ROW.pack(*a, *b, c, 0) for _, a, b, c in cases())


def units(w):
    exp = (w >> 23) & 255
    if exp == 255:
        raise ValueError("nonfinite word")
    mant = (w & 0x7FFFFF) + (0x800000 if exp else 0)
    return (-mant if w >> 31 else mant) << (max(1, exp) + 116)


def rne(x):
    # Smallest subnormal has value 2**117 in these units.
    mag = abs(x)
    shift = max(117, mag.bit_length() - 24)
    q, r = divmod(mag, 1 << shift)
    half = 1 << (shift - 1)
    q += int(r > half or (r == half and q % 2))
    return (-q if x < 0 else q) << shift


def replay(raw):
    mismatches = {}
    first = {}
    totals = Counter()
    failed = {23: 0, 24: 0}
    for idx, ((name, a, b, c), (bits,)) in enumerate(
        zip(cases(), struct.iter_unpack("<I", raw), strict=True)
    ):
        out = units(bits)
        terms = [units(u << 16) * units(v << 16) >> 266 for u, v in zip(a, b)]
        # Trace checks a whole MMAC, including C. Take the floor to
        # be one FP32 subnormal quantum (2**117 integer units).
        err = abs(out - units(c) - sum(terms))
        magnitude = abs(units(c)) + sum(map(abs, terms))
        for r in failed:
            failed[r] += int((err << r) > magnitude + (1 << (r + 117)))
        totals[name] += 1
        counts = mismatches.setdefault(name, Counter())
        for n in (1, 4, 8, 16):
            y = units(c)
            for j in range(0, 16, n):
                y = rne(y + sum(terms[j : j + n]))
            counts[n] += int(out != y)
            if out != y and n == 8:
                first.setdefault(name, (idx, hex(bits), y, out))
    return dict(
        cases=dict(totals),
        mismatches={k: dict(v) for k, v in mismatches.items()},
        first=first,
        trace_failures=failed,
    )


def archive():
    data = json.loads((ROOT / "tests/mmac_arithmetic.json").read_bytes())
    raw = bytes.fromhex("".join(data["fp32_le"]))
    source = Path(__file__).with_suffix(".cpp").read_bytes().replace(b"\r\n", b"\n")
    for key, blob in (("source", source), ("inputs", vectors()), ("results", raw)):
        if sha256(blob).hexdigest() != data[key + "_sha256"]:
            raise ValueError(key + " checksum")
    return raw


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input", type=Path)
    cli.add_argument("--read", type=Path)
    args = cli.parse_args()
    if args.input:
        with args.input.open("xb") as stream:
            stream.write(vectors())
    if args.read or not args.input:
        print(replay(args.read.read_bytes() if args.read else archive()))
