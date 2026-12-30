"""Deliberately narrow exact-operand decoder. Byte PCs are entry relative."""
from dataclasses import dataclass
from . import Unsupported


@dataclass(frozen=True)
class Instruction:
    pc: int
    op: str
    words: tuple[int, ...]
    imm: int | None = None

    @property
    def next_pc(self):
        return self.pc + 4*len(self.words)

    @property
    def successors(self):
        if self.op == "s_endpgm":
            return []
        if self.op == "s_cbranch_execz":
            return [self.next_pc, self.next_pc + 4*self.imm]
        return [self.next_pc]


_SIMPLE = {
    0x7d980000: "v_cmp_gt_u32_s0",
    0xbe80206a: "s_and_saveexec_b64",
    0xbf8cc07f: "s_waitcnt_lgkm0",
    0xbf8c0f70: "s_waitcnt_vm0",
    0xbf810000: "s_endpgm",
    0xbf800000: "s_nop",
}
_DOUBLE = {
    0xc00a0002: (0, "s_load_dwordx4"),
    0xdc508000: (0x01000000, "global_load_dword"),
    0xdc708000: (0x00020100, "global_store_dword"),
}


def decode(words):
    code = {}
    j = 0
    while j < len(words):
        pc, w = 4*j, words[j]
        imm, size = None, 1
        if w in _DOUBLE:
            second, op = _DOUBLE[w]
            if j+1 >= len(words) or words[j+1] != second:
                raise Unsupported(f"pc+0x{pc:x}: invalid or missing {op} second word")
            size = 2
        elif w in _SIMPLE:
            op = _SIMPLE[w]
        elif w >> 8 == 0x7d9800 and 128 <= w % 256 <= 192:
            op, imm = "v_cmp_gt_u32", w % 256 - 128
        elif w >> 15 == 0xb0000000 >> 15:
            op, imm = "s_movk_i32", w & 0x7fff
        elif w >> 15 == 0xbf880000 >> 15:
            op, imm = "s_cbranch_execz", w & 0x7fff
        elif w >> 5 == 0x24000080 >> 5:
            op, imm = "v_lshlrev_b32", w & 31
        else:
            raise Unsupported(f"pc+0x{pc:x}: unknown encoding 0x{w:08x}")
        code[pc] = Instruction(pc, op, tuple(words[j:j+size]), imm)
        j += size
    if not code or next(reversed(code.values())).op != "s_endpgm":
        raise Unsupported("missing terminal s_endpgm")
    for inst in code.values():
        if inst.op == "s_endpgm" and inst.next_pc != 4*j:
            raise Unsupported("early end in this profile")
        for target in inst.successors:
            if target not in code:
                raise Unsupported(f"pc+0x{inst.pc:x}: target 0x{target:x} is not an instruction boundary")
    return code
