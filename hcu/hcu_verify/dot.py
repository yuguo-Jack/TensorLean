"""Three observed gfx938 flash_bwd_dot_do_o shuffle tails, conditional on full wave entry."""

import argparse
from .attention import collect
from .dot_local import local_products
from pathlib import Path
from hashlib import sha256

from .capture import require
from .pipeline import check_lean, compare, encode, save

# The text binding covers register operands not decoded by Lean.
TEXT = {
    "35a8f28c1065008eabd42d50c5b8923fd392c593144f8b33c2afce7cfa9d606b": "93ce759b20ea8eec63d81be7eca62a0be544045822cbdded642379d3d59ddad8",
    "5a3c5479dba4e56a3fddedd7cae0ec52ed0f92ded7fbe4707346c3194f269149": "00010ea42ca35eab8fca561a5f0887478f295eb3ff5f1812797ed960b4bfddd0",
    "e49455e3afcd87dc2280e10bfebe8b21cfea30be1217b6798efdc81c2b420be8": "2f4a842d14d30678cd4ea9490d2344e08a0c4dc2cb3d25b609332c902c472781",
}


def decode(data, expected):
    text = []
    body = bytearray()
    cursor = None
    for line in data.splitlines():
        if "//" not in line:
            continue
        lhs, rhs = line.split("//")
        addr, words = rhs.split(":", 1)
        if cursor is None:
            cursor = int(addr, 16)
        require(cursor == int(addr, 16), "noncontiguous dot disassembly")
        for w in words.split("<")[0].split():
            body.extend(int(w, 16).to_bytes(4, "little"))
            cursor += 4
        text.append(lhs.strip())
    require(
        expected in TEXT and sha256(body).hexdigest() == expected,
        "unreviewed dot symbol",
    )
    require(
        sha256(("\n".join(text) + "\n").encode()).hexdigest() == TEXT[expected],
        "dot operand drift",
    )
    return text


def tails(text):
    # Unknown ALU results are cleared. local_products checks the input pairs.
    # The absolute addresses and cross-lane ownership are separate obligations.
    first = next(i for i, x in enumerate(text) if x.startswith("v_mbcnt_lo_"))
    require(text.count("s_load_dword s33, s[4:5], 0x1c4") == 1, "missing scalar scale")
    first = min(first, text.index("v_and_b32_e32 v0, 7, v0"))
    lanes = tuple(range(64))
    leaders = tuple(i % 8 == 0 for i in lanes)
    regs = {"v0": lanes}
    vcc = None
    masked = False
    partial = pending = ready = scaled = None
    rows = []
    masks = []
    start = None
    for i, line in enumerate(text[first:], first):
        op, *a = line.replace(",", "").split()
        op = op.removesuffix("_e32")
        if op == "s_waitcnt":
            if a == ["lgkmcnt(0)"]:
                ready = pending
                pending = None
            continue
        if op == "s_and_saveexec_b64":
            require(
                not masked
                and a == ["s[0:1]", "vcc"]
                and vcc == leaders
                and len(masks) == 3,
                "wrong output lanes",
            )
            masked = True
            continue
        if op == "s_or_b64":
            require(masked and a == ["exec", "exec", "s[0:1]"] and not masks, "restore")
            masked = False
            continue
        if op in ("s_cbranch_execz", "s_endpgm"):
            require(masked, "unexpected control transfer")
            continue
        if op == "global_store_dword":
            offset = int(a[3].split(":")[-1]) if len(a) > 3 else 0
            require(
                masked
                and scaled == a[1]
                and offset == 128 * len(rows)
                and a[0] == "v0"
                and masks == [4, 2, 1],
                "wrong dot store",
            )
            rows.append(dict(first=start, store=i, masks=masks, offset=offset))
            masks = []
            scaled = partial = None
            continue
        dst, *src = a
        if op.startswith("v_cmp"):
            u = regs.get(src[0]) if src[0] != "0" else (0,) * 64
            v = regs.get(src[1])
            require(
                dst == "vcc" and u is not None and v is not None,
                "unknown lane comparison",
            )
            if op == "v_cmp_lt_i32":
                vcc = tuple(x < y for x, y in zip(u, v))
            else:
                require(op == "v_cmp_eq_u32", "unexpected comparison")
                vcc = tuple(x == y for x, y in zip(u, v))
            continue
        if op == "ds_bpermute_b32":
            require(
                not masked and pending is None and ready is None, "unresolved gather"
            )
            if not masks:
                start = i
                partial = src[1]
            require(src[1] == partial and dst != partial, "wrong partial register")
            addresses = regs.get(src[0])
            require(addresses is not None, "unknown shuffle address")
            m = addresses[0] // 4
            require(
                all(addr == 4 * (lane ^ m) for lane, addr in enumerate(addresses)),
                "shuffle mapping",
            )
            masks.append(m)
            pending = dst
            regs.pop(dst, None)
            continue
        if op == "v_add_f32" and partial is not None and partial in src:
            require(
                ready is not None and set(src) == {partial, ready},
                "unready or wrong add",
            )
            ready = None
            partial = dst
        elif op == "v_mul_f32" and partial is not None and partial in src:
            require(
                masked and src == ["s33", partial] and not ready and not pending,
                "scale",
            )
            scaled = dst
        else:
            require(op.startswith("v_"), "unexpected tail")
            if dst.startswith("v["):
                low, high = map(int, dst[2:-1].split(":"))
                targets = {f"v{k}" for k in range(low, high + 1)}
            else:
                targets = {dst}
            require(
                not targets.intersection({pending, ready, partial, scaled}),
                "partial clobber",
            )
        x = None
        if op == "v_mbcnt_lo_u32_b32" and src == ["-1", "0"]:
            x = tuple(min(j, 32) for j in lanes)
        if op == "v_mbcnt_hi_u32_b32" and src[0] == "-1":
            require(regs.get(src[1]) == tuple(min(j, 32) for j in lanes), "mbcnt")
            x = lanes
        if (
            op in ("v_and_b32", "v_xor_b32", "v_add_u32", "v_lshlrev_b32")
            and src[1] in regs
        ):
            n = int(src[0], 0)
            fn = {
                "v_and_b32": int.__and__,
                "v_xor_b32": int.__xor__,
                "v_add_u32": int.__add__,
                "v_lshlrev_b32": int.__lshift__,
            }[op]
            x = tuple(fn(j, n) & 0xFFFFFFFF for j in regs[src[1]])
        if op == "v_cndmask_b32":
            require(src[2] == "vcc" and vcc is not None, "cndmask")
            x = tuple(regs[src[int(v)]][j] for j, v in enumerate(vcc))
        if dst.startswith("v["):
            for t in targets:
                regs.pop(t, None)
        elif x is None:
            regs.pop(dst, None)
        else:
            regs[dst] = x
    require(
        len(rows) == 4 and not masks and pending is None and ready is None,
        "incomplete reductions",
    )
    return rows


def analyze(root, binding):
    records = {}
    for name, desc in binding["static"]["symbols"].items():
        if not name.startswith("void flash_bwd_dot_do_o_kernel<"):
            continue
        digest = desc["code"]
        require(digest in TEXT and digest not in records, "unexpected dot kernel")
        text = decode((root / ("dot-" + digest + ".asm")).read_text(), digest)
        reductions = tails(text)
        local = local_products(text, {row["first"] for row in reductions})
        records[digest] = dict(reductions=reductions, local=local)
    require(records.keys() == TEXT.keys(), "missing variants")
    return records


def certificate(records, inputs):
    # Live objects follow profiler insertion order. JSON export sorts digests.
    # Use the same fragment order for both Lean files and for byte replay.
    records = dict(sorted(records.items()))
    masks = [r["masks"] for rec in records.values() for r in rec["reductions"]]
    fragments = [
        (local["width"], i, [tuple(pair) for pair in pairs])
        for local in (rec["local"] for rec in records.values())
        for i, pairs in enumerate(local["products"])
    ]
    require(
        all(row == [4, 2, 1] for row in masks) and len(masks) == 12, "shuffle pattern"
    )
    proof = f"""import Hcu.Check.Butterfly
open Hcu.Butterfly
def rows : List (List Nat) := {masks}
def localRows : List Fragment := {fragments}
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem result : (localRows.length = 12 ∧ ∀ f ∈ localRows, Valid f) ∧
    ∀ ms ∈ rows, ∀ lane, lane < 64 →
    ms = [4,2,1] ∧ (∀ m ∈ ms, (lane ^^^ m) < 64) ∧
    (sources ms.reverse lane).Perm ((List.range 8).map fun j => lane/8*8+j) := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · have ok : (localRows.all fun f => decide (Valid f)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using ok
  intro ms h
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
  subst ms
  exact covered shape
#print axioms result
"""
    report = dict(
        inputs=inputs,
        records=records,
        axioms=check_lean(proof),
        products_per_lane=sum(len(row[2]) for row in fragments),
        scope="participating lanes with all input loads executed; assumes correct load addresses, complete EXEC at shuffles, v0 lane mod 8, unit scale at 0x1c4, ideal arithmetic; no inactive-row or store address proof",
    )
    return {"Dot.lean": proof.encode(), "report.json": encode(report)}


def verify(root, target, replay):
    binding = collect(root)
    records = analyze(root, binding)
    files = certificate(records, binding["inputs"])
    if replay:
        compare(target, files)
    else:
        require(not target.exists(), "new directory required")
        target.mkdir(parents=True)
        save(target, files)
    print("checked 12 local dots and reductions from", len(records), "device symbols")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("action", choices=("check", "replay"))
    cli.add_argument("root", type=Path)
    cli.add_argument("target", type=Path)
    args = cli.parse_args()
    verify(args.root, args.target, args.action == "replay")
