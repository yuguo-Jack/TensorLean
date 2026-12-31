"""Recover the products reaching each of the four shuffle roots in a dot kernel.

The projection concerns a participating lane where all row loads execute.
A symbolic source records the order of the 16-byte transaction and the
half-word within it. No register name is treated as a tensor coordinate.
"""

from dataclasses import dataclass
import re

from .capture import require


@dataclass(frozen=True)
class Packed:
    low: int | None
    high: int | None


@dataclass(frozen=True)
class Operand:
    source: int
    dtype: str


@dataclass(frozen=True)
class Terms:
    pairs: tuple
    tree: tuple


def half(x, high, dtype):
    if isinstance(x, Packed):
        source = x.high if high else x.low
        if source is not None:
            return Operand(source, dtype)


def product(x, y, pc):
    if isinstance(x, Operand) and isinstance(y, Operand):
        require(x.dtype == y.dtype, "mixed packed operands")
        a, b = sorted((x.source, y.source))
        return Terms(((a, b, x.dtype),), ("mul", pc, a, b))


def add(x, y, pc, fused=False):
    if isinstance(x, Terms) and isinstance(y, Terms):
        if fused:
            require(x.tree[:2] == ("mul", pc), "nonlocal FMA")
            tree = ("fma", pc, *x.tree[2:], y.tree)
        else:
            tree = ("add", pc, x.tree, y.tree)
        return Terms(x.pairs + y.pairs, tree)


def vector(reg):
    m = re.fullmatch(r"v\[(\d+):(\d+)\]", reg)
    if m:
        a, b = map(int, m.groups())
        require(a <= b < 256, "invalid VGPR range")
        return [f"v{i}" for i in range(a, b + 1)]
    return [reg]


def local_products(text, roots, *, trees=None):
    regs = {}
    pending = {}
    count = 0
    rows = []
    loads = []
    for i, line in enumerate(text):
        if line.startswith("s_waitcnt") and "vmcnt(0)" in line:
            regs.update(pending)
            pending.clear()
        if not line.startswith(("global_load", "v_", "ds_")):
            continue
        op, rest = line.split(" ", 1)
        parts = rest.split(", ")
        dst = parts[0]
        src = [x.split()[0] for x in parts[1:]]
        targets = vector(dst)
        if op == "global_load_dwordx4":
            require(len(targets) == 4 and not pending, "overlapping dot loads")
            for j, name in enumerate(targets):
                regs.pop(name, None)
                p = count * 8 + j * 2
                pending[name] = Packed(p, p + 1)
            loads.append(i)
            count += 1
            continue
        if not count:
            continue
        for arg in parts:
            for name in vector(arg.split()[0]):
                require(name not in pending, "dot VGPR used before VM completion")
        if i in roots:
            require(op == "ds_bpermute_b32", "wrong reduction root")
            total = regs.get(src[1])
            require(isinstance(total, Terms), f"unknown dot partial at {i}")
            rows.append(total.pairs)
            if trees is not None:
                trees.append(total.tree)
        if op == "v_pk_mul_f32":
            require(len(targets) == 2 and "op_sel" not in rest, "unknown packed select")
            left, right = map(vector, src)
            require(len(left) == len(right) == 2, "packed width")
            results = [product(regs.get(a), regs.get(b), i) for a, b in zip(left, right)]
            regs.update(zip(targets, results))
            continue
        a, b, c = ([regs.get(t) for t in src] + [None] * 3)[:3]
        value = None
        if op == "v_and_b32_e32" and src[0] == "0xffff0000":
            value = half(b, True, "bf16")
        elif op == "v_lshlrev_b32_e32" and src[0] == "16":
            value = half(b, False, "bf16")
        elif op == "v_lshrrev_b32_e32" and src[0] == "16" and isinstance(b, Packed):
            value = Packed(b.high, None)
        elif op == "v_cvt_f32_f16_e32":
            value = half(a, False, "fp16")
        elif op == "v_cvt_f32_f16_sdwa":
            require(
                rest.endswith("dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_1"),
                "sdwa",
            )
            value = half(a, True, "fp16")
        elif op == "v_fma_mix_f32":
            require(rest.endswith("op_sel_hi:[1,1,0]"), "mix mode")
            high = " op_sel:[1,1,0]" in rest
            require(high or " op_sel:" not in rest, "mix select")
            value = add(product(half(a, high, "fp16"), half(b, high, "fp16"), i), c, i, True)
        elif op == "v_mul_f32_e32":
            value = product(a, b, i)
        elif op == "v_fma_f32":
            value = add(product(a, b, i), c, i, True)
        elif op == "v_fmac_f32_e32":
            value = add(product(a, b, i), regs.get(dst), i, True)
        elif op == "v_add_f32_e32":
            value = add(a, b, i)
        for name in targets:
            regs.pop(name, None)
        if value is not None:
            regs[dst] = value
    require(not pending and count in (8, 16) and len(rows) == 4, "partial windows")
    width = count
    dtype = rows[0][0][2]
    for row, pairs in enumerate(rows):
        expected = [
            (p, p + 4 * width, dtype) for p in range(row * width, (row + 1) * width)
        ]
        require(sorted(pairs) == expected, f"unpaired dot terms in row {row}: {pairs}")
    return dict(
        loads=loads,
        width=width,
        dtype=dtype,
        products=[[[x, y] for x, y, _ in pairs] for pairs in rows],
    )
