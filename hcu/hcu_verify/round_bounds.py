"""Apply the proved groupedError formula with exact rational arithmetic."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct

from . import rounding as r

OBSERVATION = "80181e7ea853c501190075b75078b7f451be4d0f070b1853c64f06f344b26a0e"


def bound(dot, size, groups):
    factor = (1 + Fraction(1, 2**24)) ** groups
    error = (factor - 1) * size + groups * factor / 2**150
    return error + (abs(dot) + error) / 2**8 + Fraction(1, 2**134)


def review(data):
    meta = json.loads(data)
    result = r.check(meta)
    raw = bytes.fromhex(meta["words"])
    outliers = []
    changed = 0
    # Every generated product is an integer multiple of 2^-27; absolute
    # partial sums are <=640. Scale to integers before the reference sums.
    scale = 2**27
    for j, ((u,), x) in enumerate(
        zip(struct.iter_unpack("<H", raw), r.vectors(), strict=True)
    ):
        units = [int(v * scale) for v in x]
        if any(a / scale != v for a, v in zip(units, x, strict=True)):
            raise ValueError("product outside the dyadic grid")
        parts = [sum(units[i : i + 8]) for i in range(0, r.K, 8)]
        dot = Fraction(sum(units), scale)
        size = Fraction(sum(map(abs, parts)), scale)
        error = abs(Fraction(r.decode(u)) - dot)
        changed += bool(error)
        if error > bound(dot, size, len(parts)):
            outliers.append(j)
    return dict(
        result,
        raw_sha256=sha256(data).hexdigest(),
        unequal_exact=changed,
        bound_violations=outliers,
        width=8,
        steps=r.K // 8,
    )


def archived():
    data = r.ARCHIVE.read_bytes()
    if sha256(data).hexdigest() != OBSERVATION:
        raise ValueError("cancellation observation changed")
    result = review(data)
    if result["mismatches"]["8"] or result["bound_violations"]:
        raise ValueError("archived results disagree with the grouped model")
    return result


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("observation", type=Path, nargs="?")
    path = parser.parse_args().observation
    report = review(path.read_bytes()) if path else archived()
    print(json.dumps(report, indent=2))
    if report["mismatches"]["8"] or report["bound_violations"]:
        raise SystemExit(1)
