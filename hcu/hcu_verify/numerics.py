"""Finite cancellation probes. A matching hypothesis is not a device specification."""

import argparse
from collections import Counter
import csv
from itertools import permutations
import json
from pathlib import Path
from struct import pack, unpack


def cases():
    for i, j, k in permutations(range(16), 3):
        yield i, j, k, 24, 1
    for p in range(10, 51):
        for sign in (-1, 1):
            for i, j, k in permutations((0, 7, 8)):
                yield i, j, k, p, sign


def read_csv(text):
    rows = list(csv.DictReader(text.splitlines()))
    params = list(cases())
    if len(rows) != len(params):
        raise ValueError(f"expected {len(params)} records, got {len(rows)}")
    out = []
    for idx, (row, inputs) in enumerate(zip(rows, params)):
        if tuple(int(row[x]) for x in ("id", "plus", "tiny", "minus", "p", "sign")) != (
            idx,
            *inputs,
        ):
            raise ValueError(f"probe parameters differ at record {idx}")
        out.append(int(row["bits"], 16))
    return out


def fp32(x):
    return unpack("<f", pack("<f", x))[0]


def bits(x):
    return unpack("<I", pack("<f", x))[0]


def predict(i, j, k, p, sign):
    # All intermediate exact sums here are representable in binary64:
    # there are only three nonzero powers, with p <= 50.
    v = [0.0] * 16
    v[i], v[j], v[k] = 1.0, sign * 2.0 ** (-p), -1.0
    seq = 0.0
    for x in v:
        seq = fp32(seq + x)
    return {
        "serial": bits(seq),
        "single": bits(sum(v)),
        "two_pass": bits(fp32(sum(v[:8])) + sum(v[8:])),
        "two_rounded_halves": bits(fp32(sum(v[:8])) + fp32(sum(v[8:]))),
    }


def summarize(outputs):
    params = list(cases())
    if len(outputs) != len(params):
        raise ValueError("incomplete cancellation probe")
    groups = {}
    for idx, (got, inputs) in enumerate(zip(outputs, params)):
        if not 0 <= got < 2**32:
            raise ValueError(f"invalid FP32 bits at {idx}")
        name = "position" if idx < 3360 else "precision"
        result = groups.setdefault(
            name, {"count": 0, "zero": 0, "mismatches": Counter(), "first": {}}
        )
        result["count"] += 1
        result["zero"] += got == 0
        for model, want in predict(*inputs).items():
            result["mismatches"][model] += got != want
            if got != want:
                result["first"].setdefault(
                    model, dict(id=idx, inputs=inputs, got=f"{got:08x}", want=f"{want:08x}")
                )
    return groups


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    print(json.dumps(summarize(read_csv(parser.parse_args().csv.read_text())), indent=2))
