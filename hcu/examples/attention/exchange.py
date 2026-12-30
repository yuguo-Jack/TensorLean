"""Verify all wave64 shuffle bins and matrix halfwords, including private runs."""

from pathlib import Path
import json
from hashlib import sha256
import struct
import sys

MASKS = (
    (1 << 64) - 1,
    0,
    1,
    1 << 63,
    0xAAAAAAAAAAAAAAAA,
    0xFFFFFFFF,
    0x13579BDF2468ACE0,
    0xFFFFFFFEFFFFFFFD,
)
HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "tests" / "exchange.json"


def halfword(b, lane, j):
    peer = 16 * (lane // 16) + lane % 16 // 4 + 4 * (j % 4)
    component = 2 * (lane % 4) + j // 4
    return (b // 64) * 512 + (peer ^ (b % 64)) * 8 + component


def expected():
    return [
        1 + halfword(b, t, j) for b in range(128) for t in range(64) for j in range(8)
    ]


def check(record):
    lines = []
    for active in MASKS:
        k = active.bit_count()
        # Every ordered pair of source and destination lanes occurs eight times.
        bins = ((64 - k) * 512, k * (64 - k) * 8, k * k * 8)
        lines.append(f"gather {active:016x} " + " ".join(map(str, bins)) + " 0")
    digest = sha256(struct.pack("<65536H", *expected())).hexdigest()
    if (
        record["bins"] != lines
        or record["matrix"] != digest
        or record["source"] != sha256((HERE / "gather.hip").read_bytes()).hexdigest()
    ):
        raise ValueError("exchange observations differ from model")
    return dict(
        gather=262144,
        matrix=65536,
        evidence=record,
        scope="observed XOR addresses and masks, not universal ISA semantics",
    )


def archived():
    return check(json.loads(DATA.read_bytes()))


def extract(root):
    listing = (root / "hip.asm").read_text()
    for word in ("D87E0000", "D9F00000", "D9F00400"):
        if listing.count(word) != 1:
            raise ValueError("unexpected instruction " + word)
    raw = (root / "matrix.bin").read_bytes()
    for i, (a, b) in enumerate(
        zip(struct.unpack("<65536H", raw), expected(), strict=True)
    ):
        if a != b:
            raise ValueError(
                f"block {i // 512} lane {i // 8 % 64} half {i % 8}: {a} != {b}"
            )
    return check(
        dict(
            bins=(root / "observed.txt").read_text().splitlines(),
            matrix=sha256(raw).hexdigest(),
            source=sha256((HERE / "gather.hip").read_bytes()).hexdigest(),
            assembly=sha256(listing.encode()).hexdigest(),
        )
    )


if __name__ == "__main__":
    print(
        json.dumps(
            extract(Path(sys.argv[1])) if len(sys.argv) > 1 else archived(), indent=2
        )
    )
