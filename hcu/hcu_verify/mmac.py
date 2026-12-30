"""Compare a complete physical-slot basis sweep to the gfx938 layout hypothesis."""
import argparse
import csv
from pathlib import Path


def expected(a, b):
    # Tuple = logical row (A) or column (B), and reduction coordinate.
    def unpack(slot):
        lane, component = divmod(slot, 4)
        group, rc = divmod(lane, 16)
        return rc, 4*group + component

    row, k = unpack(a)
    col, other = unpack(b)
    if k != other:
        return -1
    component, group = divmod(col, 4)
    return 4*(row + 16*group) + component


def check(rows):
    hits = [0]*256
    seen = set()
    for a, b, d in rows:
        if not 0 <= a < 256 or not 0 <= b < 256 or (a, b) in seen:
            raise ValueError(f"invalid or repeated pair {(a, b)}")
        seen.add((a, b))
        want = expected(a, b)
        if d != want:
            raise ValueError(f"A slot {a}, B slot {b}: expected {want}, got {d}")
        if d >= 0:
            hits[d] += 1
    if len(seen) != 65536 or hits != [16]*256:
        raise ValueError(f"incomplete sweep: {len(seen)} pairs, {sum(hits)} hits")
    return len(seen), sum(hits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    config = parser.parse_args()
    with config.csv.open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream)
        if next(reader, None) != ["a", "b", "d"]:
            raise ValueError("expected a,b,d header")
        count, hits = check(tuple(map(int, line)) for line in reader)
    print(f"Observed {count} pairs, {hits} hits; all 256 outputs received 16 hits each.")
