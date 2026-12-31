"""Probe MMAC permutation sensitivity and test a falsifiable alignment model.

Inputs are integer words in physical order. No captured code is run.
The paired rows differ only by swapping a pair of exact unit terms.
"""

from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import base64
import json
import struct
import zlib

if __package__:
    from .arithmetic import ONE, ROOT, ROW, archive, cases, rne, units
else:
    from arithmetic import ONE, ROOT, ROW, archive, cases, rne, units


def swaps():
    for start in (0, 8):
        for i, j in combinations(range(start, start + 8), 2):
            slots = [k for k in range(start, start + 8) if k not in (i, j)]
            for p in (47, 48, 49, 50, 60, 90, 112):
                for mant in (0, 1, 64, 127):
                    for pattern in (0, 1, 2, 5, 6, 9, 10, 25, 38, 85, 170, 409, 614, 1365, 2730):
                        a = [0] * 16
                        for t, k in enumerate(slots):
                            v = (pattern >> (2*t)) & 3
                            if v:
                                a[k] = (127-p)*128 + mant + (0x8000 if v == 2 else 0)
                        for flip in (False, True):
                            a[i], a[j] = (ONE|0x8000, ONE) if flip else (ONE, ONE|0x8000)
                            yield a[:], [ONE]*16, 0


def values(a, b):
    return [units(x << 16)*units(z << 16) >> 266 for x, z in zip(a, b, strict=True)]


def candidate(a, b, c):
    """Hypothesis only. Seven counterexamples survive in the wide cohort."""
    y = units(c)
    terms = values(a, b)
    exps = [max(1, (x >> 7) & 255) + max(1, (z >> 7) & 255) - 254
            if x % 32768 and z % 32768 else -999 for x, z in zip(a, b, strict=True)]
    for j in (0, 8):
        ts = terms[j:j+8] + [y]
        es = exps[j:j+8] + [abs(y).bit_length()-267 if y else -999]
        top = max(es)
        neg = ts[es.index(top)] < 0
        d = 1 << max(0, top-48+266)
        oriented = [-v if neg else v for v in ts]
        total = sum(-(-v//d) for v in oriented)
        sticky = any(v % d for v in oriented)
        if sticky:
            total = max(1, total-1) if total > 0 else min(total, -1)
        mag = abs(total*d)
        shift = max(117, mag.bit_length()-24)
        q, r = divmod(mag, 1 << shift)
        mid = 1 << (shift-1)
        q += int(r > mid or (r == mid and (sticky or q % 2)))
        y = (-q if (total < 0) != neg else q) << shift
    return y


def within(a, b, c, out, p):
    # Construct a displacement *before* RNE. This is only an existence
    # test, not a reconstruction of the unobserved internal mantissa.
    terms = values(a, b)
    exact = units(c) + sum(terms)
    mag = abs(units(c)) + sum(map(abs, terms))
    demand = units(out)-exact
    radius = (10*mag) >> p
    delta = min(max(demand, -radius), radius)
    return rne(exact + delta) == units(out)


def words(raw):
    return [x for x, in struct.iter_unpack("<I", raw)]


def vectors():
    return b"".join(ROW.pack(*a, *b, c, 0) for a, b, c in swaps())


def fit(a, b, c, y, p):
    """Find perturbations in 2^-266 units. None is inconclusive."""
    t = values(a, b)
    first = units(c) + sum(t[:8])
    radius = (10*(abs(units(c)) + sum(map(abs, t[:8])))) >> p
    aimed = min(max(y-sum(t[8:]), first-radius), first+radius)
    for n in (first, first+radius, first-radius, aimed):
        v = rne(n)
        x = v + sum(t[8:])
        slack = (10*(abs(v) + sum(map(abs, t[8:])))) >> p
        delta = min(max(y-x, -slack), slack)
        if rne(x+delta) == y:
            return n-first, v, delta
    return None


def verify(a, b, c, y, witness, p):
    if witness is None:
        return False
    t = values(a, b)
    seed = units(c)
    lo, mid, hi = witness
    for x, v, d, ts in ((seed, mid, lo, t[:8]), (mid, y, hi, t[8:])):
        if (abs(d) << p) > 10*(abs(x) + sum(map(abs, ts))):
            return False
        if rne(x + sum(ts) + d) != v:
            return False
    return True


def replay(data):
    outs = words(data)
    if len(outs) != 47040:
        raise ValueError("wrong swap count")
    changed = inverted = failed = tight = conflicts = 0
    for i, ((a, b, c), r) in enumerate(zip(swaps(), outs, strict=True)):
        if i % 2:
            changed += int(outs[i-1] != r)
            inverted += int((outs[i-1] ^ r) == 0x80000000 and r % (1 << 31) != 0)
        conflicts += int(candidate(a, b, c) != units(r))
        failed += int(not within(a, b, c, r, 48))
        tight += int(not within(a, b, c, r, 50))
    old = []
    incompatible = []
    for i, ((name, a, b, c), r) in enumerate(zip(cases(), words(archive()), strict=True)):
        if not verify(a, b, c, units(r), fit(a, b, c, units(r), 48), 48):
            incompatible.append(i)
        if candidate(a, b, c) != units(r):
            old.append((name, i))
    return dict(changed=changed, inverted=inverted, failures48=failed, failures50=tight,
                candidate_swaps=conflicts, candidate_other=old, no_witness=incompatible, sign_pair=outs[490:492])


def recorded():
    meta = json.loads((ROOT / "tests/mmac_order.json").read_bytes())
    raw = zlib.decompress(base64.b64decode("".join(meta["compressed"]), validate=True))
    src = Path(__file__).with_name("arithmetic.cpp").read_bytes().replace(b"\r\n", b"\n")
    for k, b in (("source", src), ("inputs", vectors()), ("outputs", raw)):
        if sha256(b).hexdigest() != meta[k]:
            raise ValueError("MMAC swap mismatch " + k)
    return raw


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input", type=Path)
    cli.add_argument("--read", type=Path)
    args = cli.parse_args()
    if args.input:
        with args.input.open("xb") as f:
            f.write(vectors())
    if args.read or not args.input:
        print(replay(args.read.read_bytes() if args.read else recorded()))
