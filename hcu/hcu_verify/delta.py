"""Project the private dense BF16 dot to a lane and address interpreter.

The pinned byte AND text digests in dot.decode bind the two analyses.
Never archive the generated instruction array or disassembly.
"""
import re
from .capture import require
from . import dot

KEY = "e49455e3afcd87dc2280e10bfebe8b21cfea30be1217b6798efdc81c2b420be8"

OPS = {
    "s_mov_b32": "mv", "v_mov_b32": "mv", "s_mov_b64": "pair",
    "s_and_saveexec_b64": "save", "s_cselect_b32": "sel", "s_cselect_b64": "sel2",
    "s_and_b64": "both", "s_or_b64": "either", "s_xor_b64": "inv",
    "s_mul_i32": "mul", "s_mul_hi_u32": "upper", "s_ashr_i32": "sign",
    "s_lshl_b32": "shl", "s_lshl_b64": "shl2", "v_and_b32": "band",
    "s_add_i32": "add", "s_sub_i32": "sub", "v_add_u32": "add",
    "v_cmp_gt_i32": "gt", "v_cmp_eq_u32": "veq", "v_cmp_le_i32": "vle",
}
CMP = {
    "s_cmp_eq_u32": "eq", "s_cmp_lg_u32": "ne", "s_cmp_le_i32": "le",
    "s_cmp_eq_u64": "eq2", "s_cmp_lg_u64": "ne2", "s_bitcmp0_b32": "bit0",
}
BRANCH = {"s_cbranch_scc0": "bz", "s_cbranch_scc1": "bnz",
          "s_cbranch_vccz": "vz", "s_cbranch_execz": "ez"}


def operand(s):
    if s in {"vcc", "exec"}:
        return {"vcc": 106, "exec": 126}[s]
    reg = re.fullmatch(r"([vs])(?:([0-9]+)|\[([0-9]+):([0-9]+)\])", s)
    if reg:
        return (256 if reg[1] == "v" else 0) + int(reg[2] or reg[3])
    return 512 + int(s, 0) % (1 << 32)


def translate(line, pc, addresses, indices):
    op, *args = line.replace(",", "").split()
    op = op.removesuffix("_e32").removesuffix("_e64")
    if op in BRANCH:
        target = indices[addresses[pc] + 4 * (1 + int(args[0]))]
        return BRANCH[op], target
    if op.startswith("s_load_dword"):
        width = {"s_load_dword": 1, "s_load_dwordx2": 2, "s_load_dwordx4": 4}[op]
        return "arg", operand(args[0]), int(args[2], 0), operand(args[1]), width
    if op == "s_waitcnt":
        return ("skip",)
    if op == "s_endpgm":
        return ("halt",)
    if op == "global_store_dword":
        return "write", operand(args[0]), operand(args[2]), int(args[3][7:]) if len(args) == 4 else 0
    if op == "global_load_dwordx4":
        require(args[2:] == ["off"], "displaced delta input")
        return "read", operand(args[0]), operand(args[1])
    a = list(map(operand, args))
    if op in OPS:
        return OPS[op], *a
    if op in CMP:
        return CMP[op], 254, *a
    if op in ("s_add_u32", "s_addc_u32"):
        return ("low" if op == "s_add_u32" else "high"), *a, 254
    if op in ("v_add_co_u32", "v_addc_co_u32"):
        require(a[1] == 106 and (len(a) == 4 or a[4] == 106), "vector carry")
        return ("low" if op == "v_add_co_u32" else "high"), a[0], a[2], a[3], 106
    if op == "v_mad_u64_u32":
        return "mad", a[0], a[2], a[3], a[4], a[1]
    if op in ("v_lshrrev_b32", "v_lshlrev_b32", "v_lshlrev_b64"):
        return ("shr" if "shr" in op else "shl2" if op.endswith("64") else "shl"), a[0], a[2], a[1]
    if op in {"v_add_f32", "v_mul_f32", "v_pk_mul_f32", "v_fmac_f32", "ds_bpermute_b32",
              "v_mbcnt_lo_u32_b32", "v_mbcnt_hi_u32_b32", "v_xor_b32", "v_cndmask_b32",
              "v_cmp_lt_i32"}:
        # Project away the data calculation only after dot.tails and
        # local_products have independently followed those instructions.
        return "kill", a[0], 2 if op in ("v_pk_mul_f32", "v_cmp_lt_i32") else 1
    raise ValueError(f"unhandled delta opcode at {pc}: {op}")


def extract(root, fixture):
    asm = (root / f"dot-{KEY}.asm").read_text()
    text = dot.decode(asm, KEY)
    reductions = dot.tails(text)
    local = dot.local_products(text, {x["first"] for x in reductions})
    require(fixture["calls"][0][1] == KEY and fixture["dots"][KEY] == {
        "reductions": reductions, "local": local}, "unbound delta reduction")
    addresses = [int(line.split("//")[1].split(":")[0], 16)
                 for line in asm.splitlines() if "//" in line]
    index = {addr: pc for pc, addr in enumerate(addresses)}
    require(len(index) == len(text) == 480 and text[17] == "s_waitcnt lgkmcnt(0)",
            "dense dot load fence or length")
    return [translate(line, pc, addresses, index) for pc, line in enumerate(text)]


def decl(code):
    def inst(op, *a):
        return "⟨." + op + "," + ",".join(map(str, a + (0,)*(5-len(a)))) + "⟩"
    return "def dotCode : Array Delta.Inst := #[" + ", ".join(inst(*x) for x in code) + "]"

# Single-operand edits to the projected program, after the text binding.
# Exercise scale, pointers, predicates, carries, lane and stripe selection.
EDITS = [(1, 2, 640), (7, 2, 112), (8, 2, 568), (9, 2, 128),
         (11, 2, 112), (14, 2, 640), (110, 2, 36), (128, 3, 514),
         (135, 2, 28), (158, 2, 560), (161, 2, 10), (174, 4, 254),
         (192, 2, 609), (204, 3, 517), (208, 2, 265), (255, 3, 289),
         (277, 2, 265), (336, 3, 289), (345, 2, 515), (388, 3, 513),
         (401, 2, 126), (406, 2, 8), (430, 3, 0), (478, 3, 256)]


def declarations(root, fixture):
    code = extract(root, fixture)
    products = fixture["dots"][KEY]["local"]["products"]
    parts = [[tuple(p) for p in row] for row in products]
    lines = [decl(code),
             f"def dotPairs : Delta.Pairs := fun j => ({parts} : List (List (Nat × Nat)))[j]?.getD []"]
    checks = []
    for pc, index, value in EDITS:
        field = ("op", "dst", "x", "y", "z", "aux")[index]
        require(code[pc][index] != value, "no-op delta edit")
        changed = f"(dotCode.set! {pc} {{ dotCode[{pc}]! with {field} := {value} }})"
        checks.append("!Delta.accepted " + changed)
    # At 128 rows, changing the second stripe guard from +32 to +33
    # does not change any EXEC bit or the computed load addresses.
    checks.append("Delta.accepted (dotCode.set! 192 { dotCode[192]! with x := 545 })")
    lines.append("def dotNegatives := " + " && ".join(checks))
    return lines
