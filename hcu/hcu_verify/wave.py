"""A pinned gfx938 disassembly interpreter for masked BF16 specializations.

The trace is untrusted diagnostic evidence. Memory transports symbols rather
than random values. Only the two power-of-two denominators observed in the
eight direct launches are supported. Scalar and vector operands are read
before any result is committed. All addresses are byte addresses.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
import struct

from .capture import require
from .flow import parse
from .survey import survey

OBJECT = "608cf22bf1080cc17ed832f3add56f4a85a3a53ea00e0ea6b83f4e41f7192c8a"
TEXT = "969b000c445845d445a7925f26f348311beed7d102aec0f5aa81602df0c05143"
U = (1 << 32) - 1
FULL = (1 << 64) - 1
ARGS, A, B, OUT, MASK = [i * (1 << 33) - 256 for i in range(1, 6)]


def signed(x):
    return (x ^ (1 << 31)) - (1 << 31)


ARCHIVE = "226161a2f35b27ac83eaa63cd1fe3a092531777202a2a453cd9563936873e766"


def compile_rows(image, asm, entry, *, archived=False):
    require(
        sha256(image).hexdigest() == (ARCHIVE if archived else OBJECT),
        "unreviewed masked specialization",
    )
    return project_rows(image, asm, entry, TEXT)


def project_rows(image, asm, entry, expected_text):
    info = survey(image, asm, entry)
    _, rows = parse(asm, entry, limit=65536)
    lines = [line.split("//")[0].strip() for line in asm.splitlines() if "//" in line]
    require(
        sha256(("\n".join(lines) + "\n").encode()).hexdigest() == expected_text,
        "disassembler operand text changed",
    )
    code = {}
    for (pc, row), line in zip(rows.items(), lines, strict=True):
        op, *args = line.replace(",", "").split()
        require(row.op == op, "opcode mismatch")
        after = pc + 4 * len(row.words)
        if op.startswith(("s_branch", "s_cbranch")):
            args = [row.edges()[-1]]
        code[pc] = op.removesuffix("_e32").removesuffix("_e64"), args, after
    return code, info


@lru_cache(None)
def reg(name):
    if name == "4.0":
        return None, 0x40800000
    if name in ("exec", "vcc", "m0"):
        return name, 1
    if name[0] not in "sv":
        return None, int(name, 0)
    if "[" in name:
        a, b = map(int, name[2:-1].split(":"))
        return a, b - a + 1
    return int(name[1:]), 1


# Symbolic accumulator: the bit set contains precisely the K coordinates used.
@dataclass(frozen=True, slots=True)
class Dot:
    expert: int
    row: int
    col: int
    terms: int


def round_word(op, args):
    x = args[0]
    if op == "v_bfe_u32" and isinstance(x, Dot) and args[1:] == [16, 1]:
        return ("tie", x)
    if op == "v_add3_u32" and isinstance(x, Dot) and args[1:] == [("tie", x), 32767]:
        return ("biased", x)
    if op == "v_lshrrev_b32" and x == 16 and args[1][0] == "biased":
        return ("bf16", args[1][1])
    raise ValueError(f"invalid rounding {op} {args}")


def alu(op, a):
    x = a[0]
    if op in ("v_mov_b32", "v_mov_b64"):
        return x
    if op == "v_perm_b32":
        require(a[2] == 0x05040100, "unsupported byte select")
        return (a[1], x)
    y = a[1] if len(a) > 1 else 0
    if not isinstance(x, int) or not isinstance(y, int):
        return round_word(op, a)
    if op == "v_add3_u32":
        return x + y + a[2]
    if op == "v_add_u32":
        return x + y
    if op == "v_subrev_u32":
        return y - x
    if op == "v_mul_lo_u32":
        return x * y
    if op == "v_and_b32":
        return x & y
    if op == "v_or_b32":
        return x | y
    if op == "v_or3_b32":
        return x | y | a[2]
    if op == "v_lshlrev_b32":
        return y << (x % 32)
    if op == "v_lshlrev_b64":
        return y << (x % 64)
    if op == "v_lshrrev_b32":
        return y >> (x % 32)
    if op == "v_ashrrev_i32":
        return signed(y) >> (x % 32)
    if op == "v_lshl_add_u32":
        return (x << (y % 32)) + a[2]
    if op == "v_lshl_or_b32":
        return (x << (y % 32)) | a[2]
    if op == "v_add_lshl_u32":
        return (x + y) << (a[2] % 32)
    if op == "v_bfe_u32":
        return (x >> (y % 32)) & ((1 << (a[2] % 32)) - 1)
    if op == "v_cvt_f32_u32":
        return fbits(x)
    if op == "v_rcp_iflag_f32":
        require(x in (fbits(1), fbits(2)), "unsupported reciprocal")
        return fbits(1 / fval(x))
    if op == "v_mul_f32":
        return fbits(fval(x) * fval(y))
    if op == "v_cvt_u32_f32":
        return int(fval(x))
    raise ValueError(op)


def fbits(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def fval(x):
    return struct.unpack("<f", struct.pack("<I", x))[0]


def split(x):
    return [x & U, (x >> 32) & U]


@lru_cache(131072)
def unpack_b(n, p):
    q = (p // 512 % (n // 16)) * 16 + p // 8 % 16
    j = (q // 32) * 32 + (q % 4) * 8 + (q // 4 % 4) * 2 + q % 32 // 16
    k = p // 512 // (n // 16) * 32 + p // 128 % 4 * 8 + p % 8
    return j, k


class Group:
    def __init__(self, case, bid, grid, outputs, final_pc=0x1A4):
        self.final_pc = final_pc
        require(final_pc in (0x1A4, 0x1B0), "unknown masked kernel")
        self.b_mode = 0x4080 if final_pc == 0x1B0 else 0
        self.m, self.n, self.k, *self.valid = case
        self.grid = grid
        self.bid = bid
        self.outputs = outputs
        self.args = (
            split(A)
            + split(B)
            + split(OUT)
            + split(MASK)
            + [2, self.m, self.n, self.k, self.n // 256, 0, 0, None, grid]
        )
        self.lds = {}
        self.writing = {}
        self.reading = set()
        self.stats = Counter()
        self.pcs = set()
        self.edges = set()
        self.fences = []
        self.epochs = []
        self.by_wave = [set() for _ in range(4)]
        self.tiles = []
        self.tile = None

    def scalar(self, addr, words):
        for base, values in [(ARGS, self.args), (MASK, self.valid)]:
            off = (addr - base) // 4
            if addr % 4 == 0 and 0 <= off <= len(values) - words:
                return values[off : off + words]
        raise ValueError(f"unmapped scalar {addr:x}")

    def fetch(self, addr, base):
        length = self.m if base == A else self.n
        p = (addr - base) // 2
        require(
            addr % 16 == 0 and 0 <= p <= 2 * length * self.k - 8,
            f"input address {addr:x}",
        )
        e, t = divmod(p, length * self.k)
        i, k = divmod(t, self.k) if base == A else unpack_b(self.n, t)
        require(k + 8 <= self.k and k % 8 == 0, "crossed K vector")
        self.stats["a_vectors" if base == A else "b_vectors"] += 1
        return [(base, e, i, k + d) for d in (0, 2, 4, 6)]

    def write_lds(self, addr, data):
        require(0 <= addr <= 32768 - 16 and addr % 16 == 0, "LDS store range")
        require(
            addr not in self.writing and addr not in self.reading,
            "LDS conflict before barrier",
        )
        self.writing[addr] = data
        self.stats["lds_write"] += 1

    @staticmethod
    def footprint(access):
        if not access:
            return 0
        tag = min(access) // 16384
        require(
            tag in (0, 1)
            and set(access) == set(range(16384 * tag, 16384 * (tag + 1), 16)),
            "partial or split LDS slot",
        )
        return tag + 1

    def read_lds(self, addr, wave=0):
        require(
            addr in self.lds and addr not in self.writing, "LDS read before publish"
        )
        require(addr not in self.by_wave[wave], "repeated LDS vector in a wave")
        self.by_wave[wave].add(addr)
        self.reading.add(addr)
        self.stats["lds_read"] += 1
        return self.lds[addr]

    def store(self, addr, values, wave, lane, pc, base):
        require(
            len(values) == 4
            and all(type(pair) is tuple and len(pair) == 2 for pair in values),
            "wrong store size",
        )
        p = (addr - OUT) // 2
        m, n = self.m, self.n
        require(
            addr % 16 == 0 and 0 <= p <= 2 * m * n - 8 and p not in self.outputs,
            "output range/overlap",
        )
        e, t = divmod(p, m * n)
        i, j = divmod(t, n)
        require(i // 64 < (self.valid[e] + 63) // 64, "store in untouched tile")
        tile = (e, i // 64, j // 256)
        if self.tile is None:
            self.tile = tile
        require(tile == self.tile, "mixed tile before final barrier")
        require(
            i % 16 == lane % 16 and j % 128 == 32 * wave + 8 * (lane // 16),
            "wrong store owner",
        )
        # The same lane writes eight packets in a full tile. Check the
        # instruction and source VGPR even when every element is masked.
        window = 2 * ((i % 64) // 16) + (j % 256) // 128
        store_pc = (0x13C0, 0x1508, 0x16B0, 0x17E4, 0x198C, 0x1AC0, 0x1C60, 0x1D8C)
        shift = 0x30 if self.final_pc == 0x1B0 else 0
        require(
            pc == store_pc[window] - shift and base == 57 - 8 * window,
            "store instruction or packet source does not own output",
        )
        active = i < self.valid[e]
        for d, val in enumerate(v for pair in values for v in pair):
            if active:
                require(
                    val == ("bf16", Dot(e, i, j + d, (1 << self.k) - 1)),
                    f"wrong dot at {(e, i, j + d)}",
                )
            else:
                require(val == 0, "padding not zero")
        self.outputs.add(p)
        self.stats["active" if active else "zero"] += 8

    def execute(self, code):
        waves = [Wave(self, w) for w in range(4)]
        while True:
            stop = [wave.until_fence(code) for wave in waves]
            require(len(set(stop)) == 1, "barrier divergence")
            if stop[0] is None:
                require(not self.writing, "unpublished LDS at halt")
                return
            if stop[0] == self.final_pc:
                require(self.tile is not None, "empty output tile")
                self.tiles.append((*self.tile, self.bid, len(self.tiles)))
                self.tile = None
                self.lds.clear()
            require(
                all(seen == self.reading for seen in self.by_wave),
                "nonuniform LDS reads",
            )
            self.epochs.append(
                (stop[0], self.footprint(self.reading), self.footprint(self.writing))
            )
            for seen in self.by_wave:
                seen.clear()
            self.fences.append(stop[0])
            self.lds.update(self.writing)
            self.writing.clear()
            self.reading.clear()


class Wave:
    def __init__(self, g, w):
        self.g, self.w = g, w
        self.s = {4: ARGS & U, 5: ARGS >> 32, 6: g.bid, "exec": FULL}
        self.v = {0: list(range(w * 64, w * 64 + 64))}
        self.pc = 0
        self.scc = None
        self.vm = []
        self.lg = []
        self.pending = set()
        self.count = 0

    def scalar(self, r):
        key, size = reg(r)
        if key is None:
            return size
        require(("s", key) not in self.pending, "unready scalar")
        if size == 1:
            return self.s[key]
        require(size == 2 and ("s", key + 1) not in self.pending, "unready scalar pair")
        return self.s[key] | self.s[key + 1] << 32

    def put(self, r, x):
        key, size = reg(r)
        if size == 2:
            self.s[key], self.s[key + 1] = split(x)
        else:
            self.s[key] = x & (FULL if key in ("exec", "vcc") else U)

    def vec(self, r):
        if r[0] != "v" or r == "vcc":
            return [self.scalar(r)] * 64
        key, size = reg(r)
        require(("v", key) not in self.pending, "unready vector")
        if size == 1:
            return self.v[key]
        require(size == 2 and ("v", key + 1) not in self.pending, "unready vector pair")
        return [
            self.v[key][i] | self.v[key + 1][i] << 32
            if self.s["exec"] >> i & 1
            else None
            for i in range(64)
        ]

    def lanes(self):
        mask = self.s["exec"]
        return range(64) if mask == FULL else [i for i in range(64) if mask >> i & 1]

    def issue(self, q, bank, key, count):
        deps = {(bank, key + i) for i in range(count)}
        require(not self.pending & deps, "overlapping outstanding requests")
        self.pending.update(deps)
        q.append(deps)

    def wait(self, q, n):
        # Partial retirement relies on an issue-order suffix for the B requests.
        while len(q) > n:
            self.pending.difference_update(q.pop(0))

    def until_fence(self, code):
        while True:
            self.count += 1
            require(self.count < 200000, "execution fuel exhausted")
            pc = self.pc
            op, args, self.pc = code[pc]
            self.g.pcs.add(pc)
            try:
                if op == "s_endpgm":
                    require(not self.pending and self.s["exec"] == FULL, "unready exit")
                    return None
                if op == "s_barrier":
                    require(
                        self.s["exec"] == FULL and not self.pending and not self.vm,
                        "partial or unready barrier",
                    )
                    self.g.stats["ds_barrier_contract"] += bool(self.lg)
                    self.wait(self.lg, 0)
                    return pc
                if op.startswith("s_"):
                    self.salu(op, args)
                    if "branch" in op:
                        self.g.edges.add((pc, self.pc))
                elif self.s["exec"]:
                    if op.startswith(("global_", "buffer_", "ds_")):
                        self.memory(op, args, pc)
                    elif op == "v_mmac_f32_16x16x16_bf16":
                        self.mmac(args)
                    else:
                        self.valu(op, args)
            except Exception as exc:
                raise ValueError(
                    f"group={self.g.bid} wave={self.w} pc={pc:#x} {op} {args}: {exc}"
                ) from exc

    def salu(self, op, a):
        if op in ("s_setprio", "s_nop"):
            return
        if op == "s_waitcnt":
            for token in a:
                tag, num = token[:-1].split("(")
                self.wait({"vmcnt": self.vm, "lgkmcnt": self.lg}[tag], int(num))
            return
        if op == "s_branch":
            self.pc = a[0]
            return
        if op.startswith("s_cbranch"):
            take = {
                "execz": not self.s["exec"],
                "scc1": self.scc,
                "scc0": None if self.scc is None else not self.scc,
                "vccz": not self.s.get("vcc"),
                "vccnz": bool(self.s.get("vcc")),
            }[op[10:]]
            require(take is not None, "unknown condition")
            if take:
                self.pc = a[0]
            return
        if op.startswith("s_load"):
            start, size = reg(a[0])
            data = self.g.scalar(self.scalar(a[1]) + self.scalar(a[2]), size)
            self.issue(self.lg, "s", start, size)
            for i, v in enumerate(data):
                self.s[start + i] = v
            return
        if op.startswith("s_cmp"):
            x, y = map(self.scalar, a)
            if op.endswith("i32"):
                x, y = signed(x), signed(y)
            self.scc = {
                "gt": x > y,
                "eq": x == y,
                "ge": x >= y,
                "lt": x < y,
                "le": x <= y,
            }[op.split("_")[2]]
            return
        d = a[0]
        x = self.scalar(a[1])
        y = self.scalar(a[2]) if len(a) > 2 else 0
        if op.startswith("s_mov"):
            v = x
        elif op.startswith("s_cselect"):
            require(self.scc is not None, "undefined select")
            v = x if self.scc else y
        elif "saveexec" in op:
            v = self.s["exec"]
            self.s["exec"] &= ~x if "andn2" in op else x
            self.scc = bool(self.s["exec"])
        elif op == "s_add_i32":
            v = x + y
            self.scc = not -(1 << 31) <= signed(x) + signed(y) < 1 << 31
        elif op in ("s_add_u32", "s_addc_u32"):
            v = x + y + (int(self.scc) if op == "s_addc_u32" else 0)
            self.scc = v > U
        elif op == "s_sub_i32":
            v = x - y
            self.scc = not -(1 << 31) <= signed(x) - signed(y) < 1 << 31
        elif op == "s_mul_i32":
            v = x * y
        elif op == "s_mul_hi_i32":
            v = (signed(x) * signed(y)) >> 32
        elif op == "s_mul_hi_u32":
            v = x * y >> 32
        elif op == "s_brev_b32":
            v = int(f"{x:032b}"[::-1], 2)
        elif op == "s_max_i32":
            v = max(signed(x), signed(y))
            self.scc = signed(x) > signed(y)
        elif op == "s_min_i32":
            v = min(signed(x), signed(y))
            self.scc = signed(x) < signed(y)
        else:
            if op.startswith("s_andn2"):
                v = x & ~y
            elif op.startswith("s_and"):
                v = x & y
            elif op.startswith("s_or"):
                v = x | y
            elif op.startswith("s_xor"):
                v = x ^ y
            elif op.startswith("s_lshl"):
                v = x << y
            elif op == "s_lshr_b32":
                v = x >> y
            elif op == "s_ashr_i32":
                v = signed(x) >> y
            else:
                raise ValueError(op)
            self.scc = bool(v & (FULL if op.endswith("64") else U))
        self.put(d, v)

    def valu(self, op, a):
        lanes = self.lanes()
        if op == "v_readfirstlane_b32":
            self.put(a[0], self.vec(a[1])[lanes[0]])
            return
        if op.startswith("v_cmp_gt"):
            x, y = map(self.vec, a[1:])
            sign = signed if op.endswith("i32") else int
            self.put(a[0], sum(1 << i for i in lanes if sign(x[i]) > sign(y[i])))
            return
        d, size = reg(a[0])
        require(
            all(("v", d + k) not in self.pending for k in range(size)),
            "write while pending",
        )
        carry = op.startswith(("v_add_co", "v_addc_co", "v_mad_"))
        mask = 0
        vals = [self.vec(arg) for arg in a[2 if carry else 1 :]]
        dest = [self.v.setdefault(d + k, [None] * 64) for k in range(size)]
        for i in lanes:
            args = [v[i] for v in vals]
            if carry:
                x, y, *z = args
                if op.startswith("v_mad_"):
                    if op == "v_mad_i64_i32":
                        x, y = signed(x), signed(y)
                    v = x * y + z[0]
                else:
                    v = x + y + ((z[0] >> i) & 1 if z else 0)
                mask |= int(v > (FULL if size == 2 else U)) << i
            elif op == "v_cndmask_b32":
                v = args[(args[2] >> i) & 1]
            else:
                v = alu(op, args)
            dest[0][i] = v & U if isinstance(v, int) else v
            if size == 2:
                dest[1][i] = (v >> 32) & U
        if carry:
            self.put(a[1], mask)

    def descriptor(self, operand, lds):
        # The low 48 bits form the base. Do not silently mask away flags
        # selecting a different address computation or direct-to-LDS mode.
        s, count = reg(operand)
        require(
            operand.startswith("s[")
            and count == 4
            and s % 4 == 0
            and all(("s", s + i) not in self.pending for i in range(4)),
            "invalid or unready resource",
        )
        lo, hi, extent, control = (self.s[s + i] for i in range(4))
        require(
            hi >> 16 == (0x4100 if lds else self.g.b_mode)
            and control == 0x20000
            and extent == (self.g.k * 128 + 16 if lds else 1 << 31),
            "unrecognized buffer descriptor",
        )
        return lo + ((hi & 65535) << 32), extent

    def memory(self, op, a, pc):
        offset = int(a[-1].split(":")[1]) if a[-1].startswith("offset:") else 0
        lanes = self.lanes()
        if op in ("ds_write_b128", "global_store_dwordx4"):
            addr = self.vec(a[0])
            value = [self.vec(f"v{reg(a[1])[0] + k}") for k in range(4)]
            if op == "ds_write_b128":
                self.lg.append(set())
            for i in lanes:
                data = [v[i] for v in value]
                if op == "ds_write_b128":
                    self.g.write_lds(addr[i] + offset, data)
                else:
                    self.g.store(addr[i] + offset, data, self.w, i, pc, reg(a[1])[0])
            return
        lds = a[-1] == "lds"
        addr = self.vec(a[0] if lds else a[1])
        if op == "buffer_load_dwordx4":
            require(
                a[2:] == ["0", "offen", "lds"] if lds else a[3:] == ["0", "offen"],
                "unmodeled buffer offset or switch",
            )
            base, extent = self.descriptor(a[1 if lds else 2], lds)
        if not lds:
            d = reg(a[0])[0]
            self.issue(self.lg if op == "ds_read_b128" else self.vm, "v", d, 4)
            dest = [self.v.setdefault(d + k, [None] * 64) for k in range(4)]
        else:
            self.vm.append(set())
        for i in lanes:
            if op == "ds_read_b128":
                data = self.g.read_lds(addr[i] + offset, self.w)
            elif op == "global_load_dwordx4":
                data = self.g.fetch(addr[i], A)
            elif op == "buffer_load_dwordx4":
                require(0 <= addr[i] and addr[i] + 16 <= extent, "buffer bounds")
                data = self.g.fetch(base + addr[i], A if lds else B)
            else:
                raise ValueError(op)
            if lds:
                self.g.write_lds(self.s["m0"] + 16 * i, data)
            else:
                for k, v in enumerate(data):
                    dest[k][i] = v

    def fragment(self, arg, base):
        d, _ = reg(arg)
        lo = self.vec(f"v{d}")
        hi = self.vec(f"v{d + 1}")
        coords = []
        common = None
        for r in range(16):
            terms = []
            key = None
            for i in range(r, 64, 16):
                if lo[i] == hi[i] == 0 and base == A:
                    continue
                b, e, j, k = lo[i]
                require(
                    b == base and hi[i] == (b, e, j, k + 2), "corrupt halfword pair"
                )
                if key is None:
                    key = (e, j)
                require(key == (e, j), "mixed row/column")
                terms.append(k)
            if key is not None:
                require(len(terms) == 4, "incomplete fragment")
                if common is None:
                    common = terms
                require(common == terms, "inconsistent K layout")
            coords.append(key)
        return coords, common

    def mmac(self, a):
        require(
            self.s["exec"] == FULL and a[0] == a[3], "partial or non-accumulating MMAC"
        )
        rows, ka = self.fragment(a[1], A)
        cols, kb = self.fragment(a[2], B)
        require(ka is None or ka == kb, "unpaired K positions")
        bits = sum(15 << k for k in kb)
        require(bits.bit_count() == 16, "duplicate K position")
        # Each logical K fragment must enter each accumulator in the
        # very order used by Loop.accumulate, not just as a permutation.
        first = kb[0]
        require(
            first % 32 in (0, 4) and kb == [first + 8 * t for t in range(4)],
            "wrong MMAC order inside slab",
        )
        before = 32 * (first // 32) + 16 * (first % 32 // 4)
        d = reg(a[0])[0]
        for c, (e, j) in enumerate(cols):
            vec = self.vec(f"v{d + c // 4}")
            for r, key in enumerate(rows):
                lane = 16 * (c % 4) + r
                prev = vec[lane]
                if key is None:
                    require(prev == 0, "mixed padded row")
                    continue
                require(key[0] == e, "expert mismatch")
                mask = 0
                if prev != 0:
                    require(
                        isinstance(prev, Dot)
                        and (prev.expert, prev.row, prev.col) == (e, key[1], j),
                        "accumulator provenance",
                    )
                    mask = prev.terms
                require(
                    not (mask & bits) and mask.bit_count() == before, "wrong term order"
                )
                vec[lane] = Dot(e, key[1], j, mask | bits)
        self.g.stats["mmac"] += 1
