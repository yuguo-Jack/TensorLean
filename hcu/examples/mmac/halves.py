"""Split each physical 16-product case into two observed 8-product probes.

In both probes unused slots contain +0 * +1. This is a comparison of
externally visible results, not access to internal accumulator bits.
"""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import zlib

from .arithmetic import ONE, ROOT, ROW, archive, cases, units
from .order import candidate, within, words

FIRST = "c08c12f3299dbdf3b88e4392c97a1df69c516aac71b29f084852126edace5f4a"
MIDDLE = "1e8f16e03bd2fea546ca12cacf8c9a562e7e3a462a96f9d9d6da14c6835367e6"
SECOND = "2b945b18a9e5b50e2916f42b4d5f98fe2beacd3d4519cf0c6cf0c2322f2a44b3"
FINAL = "29319e4e52af22316286c81d0b0d5a2cadf8f7c2376f6f4a5f3b81e5044c1fe1"


def half(a, b, start):
    return a[start:start+8] + [0]*8, b[start:start+8] + [ONE]*8


def first():
    return b"".join(ROW.pack(*x, *y, c, 0) for _, a, b, c in cases()
                    for x, y in [half(a, b, 0)])


def second(mid):
    return b"".join(ROW.pack(*x, *y, m, 0)
                    for (_, a, b, _), m in zip(cases(), words(mid), strict=True)
                    for x, y in [half(a, b, 8)])


def recorded():
    data = json.loads((ROOT / "tests/mmac_halves.json").read_bytes())
    mid = zlib.decompress(base64.b64decode("".join(data["compressed"]), validate=True))
    # The second capture had exactly the same bits as the original.
    out = archive()
    for value, digest in [(first(), FIRST), (mid, MIDDLE), (second(mid), SECOND), (out, FINAL)]:
        if sha256(value).hexdigest() != digest:
            raise ValueError("split probe checksum")
    return mid, out


def replay(mid, out):
    mismatches = [[], []]
    conflicts = [0, 0]
    different = 0
    for i, ((_, a, b, c), m, y, old) in enumerate(
            zip(cases(), words(mid), words(out), words(archive()), strict=True)):
        different += int(y != old)
        for stage, (seed, got) in enumerate(((c, m), (m, y))):
            x, z = half(a, b, 8*stage)
            if candidate(x, z, seed) != units(got):
                mismatches[stage].append(i)
            for j, precision in enumerate((48, 50)):
                conflicts[j] += int(not within(x, z, seed, got, precision))
    return dict(rows=len(mid)//4, split_differences=different, candidate_failures=mismatches,
                failures48=conflicts[0], failures50=conflicts[1],
                middle_sha256=sha256(mid).hexdigest(), final_sha256=sha256(out).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    actions = cli.add_mutually_exclusive_group()
    actions.add_argument("--first-input", type=Path)
    actions.add_argument("--second-input", type=Path)
    actions.add_argument("--read", type=Path)
    cli.add_argument("--middle", type=Path)
    args = cli.parse_args()
    if bool(args.middle) != bool(args.second_input or args.read):
        cli.error("supply --middle exactly with --second-input or --read")
    if args.first_input or args.second_input:
        data = first() if args.first_input else second(args.middle.read_bytes())
        with (args.first_input or args.second_input).open("xb") as f:
            f.write(data)
    elif args.read:
        print(replay(args.middle.read_bytes(), args.read.read_bytes()))
    else:
        print(replay(*recorded()))
