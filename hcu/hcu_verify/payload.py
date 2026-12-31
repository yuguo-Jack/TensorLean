"""Compute candidate conversion and packing links for all dense main stores.

The private Lean verifier rechecks each instruction field, register lifetime,
and the complete set of data-store sites. Site 875 is the optional FP32 store.
"""

from hashlib import sha256
from . import main_isa as isa, dense
from .capture import require


def routes(code, *, skip=(875,), counts=(8, 16, 32)):
    dc = list(map(isa.instr, code))
    parents = isa.edges(code)

    def source(pc, reg, expected):
        reach = isa.writers(pc, reg, parents, dc)
        require(len(reach) == 1, "ambiguous epilogue value")
        (at,) = reach
        require(
            0 <= at < pc and dc[at][:2] == (expected, [reg]), "wrong epilogue source"
        )
        return at

    out = []
    for i, (op, _, regs) in enumerate(dc):
        if op != "global_store_dword" or i in skip:
            continue
        d = regs[-1]
        pack = source(i, d, "v_or_b32_sdwa")
        hi, lo = dc[pack][2]
        left = source(pack, lo, "v_cvt_bf16_f32_e32")
        right = source(pack, hi, "v_cvt_bf16_f32_sdwa")
        (x,) = dc[left][2]
        (y,) = dc[right][2]
        # The entire window has a single entry, including the OR and store.
        require(
            all(parents[j] == [j - 1] for j in range(min(left, right) + 1, i + 1)),
            "jump into packing window",
        )
        out.append([i, d, pack, lo, hi, left, x, right, y])
    require(len(out) in counts, "unexpected number of BF16 outputs")
    return out



def wide_groups(code, forward):
    """Partition by the address VGPR pair, including interleaved dK/dV."""
    skip = {1635, 1858, 1870} if forward else set()
    pairs = routes(code, skip=skip, counts=(16,) if forward else (64,))
    groups = []
    for record in pairs:
        lo, hi = isa.words(code[record[0]])
        addr = hi % 256
        if lo % 4096 == 0:
            groups.append((addr, []))
        active = next((xs for reg, xs in reversed(groups) if reg == addr), None)
        require(active is not None and lo % 4096 == 16 * len(active),
                "inconsistent dword offsets in wide output")
        active.append(record)
    require(all(len(xs) == 16 for _, xs in groups), "incomplete wide output")
    return groups


def wide_decl(code, forward, name):
    groups = wide_groups(code, forward)
    blocks = []
    for addr, rs in groups:
        start = min(min(r[5], r[7]) for r in rs)
        items = ",".join("⟨" + ",".join(map(str, r)) + "⟩" for r in rs)
        blocks.append(f"⟨{start},{rs[0][0]},{rs[-1][0]},{addr},#[{items}]⟩")
    return (f"def {name} : List WidePack.Group := [" + ",".join(blocks) + "]",
            dict(groups=len(groups), pairs=16 * len(groups), edits=64 * len(groups)))


def decl(i, records):
    return (
        f"def routes{i} : List Pack.Route := ["
        + ",".join("⟨" + ",".join(map(str, route)) + "⟩" for route in records)
        + "]"
    )


DIGEST = "101b525b5500112ab9695ba81069dee3455e7d407ba52dc3b5d7a04a6093e407"


def archive():
    return dense.evidence("pairs", DIGEST)


def certificate(fixture):
    pairs = archive()
    keys = dense.densekeys(fixture)
    require(pairs.keys() == set(keys), "changed conversion inventory")
    lines = [
        "import Hcu.Check.Pack",
        "open Hcu.Attention Hcu.Attention.Dense",
        "set_option maxHeartbeats 12000000",
        "set_option maxRecDepth 16384",
    ]
    claims = []
    terms = []
    programs = dense.programs(dense.archive(), fixture)
    for i, key in enumerate(keys):
        rs = pairs[key]
        require(
            len(rs) == (8, 32, 16)[i]
            and all(
                len(r) == 9 and all(type(x) is int and 0 <= x < 65536 for x in r)
                for r in rs
            ),
            "bad conversion records",
        )
        lines.extend(["-- " + key, dense.decl(i, programs[i]), decl(i, rs)])
        claims.append(f"Pack.Projected dense{i} routes{i}")
        terms.append("Pack.projected (by decide +kernel)")
    lines.extend(
        [
            "theorem result : " + " ∧ ".join(claims) + " := ⟨" + ",".join(terms) + "⟩",
            "#print axioms result",
        ]
    )
    src = "\n".join(lines) + "\n"
    return src.encode(), dict(
        stores=sum(map(len, pairs.values())),
        fixture=DIGEST,
        proof=sha256(src.encode()).hexdigest(),
        axioms=isa.check_lean(src),
        requires="public register routes and order; linearity, conversion/packing words and register preservation checked only in private mode; numeric conversion is a parameter",
    )
