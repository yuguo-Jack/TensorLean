"""Concrete SIMT path with symbolic input words. Never reads the client's length."""
from dataclasses import asdict

from . import Unsupported
from .decode import decode


def wave(code, start):
    indices = range(start, start + 64)
    active = set(indices)
    v0 = {i: i for i in indices}
    shifted = masked = False
    s0 = vcc = args_at = load_at = store_at = None
    args_ready = data_ready = False
    lanes = {i: {"index": i, "wave": start//64, "lane": i-start, "src": None, "dst": None}
             for i in indices}
    path, dependencies = [], []
    pc = 0

    def need(condition, reason):
        if not condition:
            raise Unsupported(f"pc+0x{pc:x}: {reason}")

    while True:
        inst = code[pc]
        nxt = inst.next_pc
        match inst.op:
            case "s_movk_i32":
                need(not masked and args_at is None, "s0 clobber")
                s0 = inst.imm
            case "v_cmp_gt_u32" | "v_cmp_gt_u32_s0":
                need(not shifted and not masked, "expected original work-item ids")
                if inst.op == "v_cmp_gt_u32_s0":
                    need(s0 is not None and args_at is None, "unknown s0")
                bound = s0 if inst.op == "v_cmp_gt_u32_s0" else inst.imm
                vcc = {i for i in active if bound > v0[i]}
            case "s_and_saveexec_b64":
                need(vcc is not None and not masked and args_at is None, "unknown VCC or clobber")
                active &= vcc
                masked = True
            case "s_cbranch_execz":
                if not active:
                    nxt = inst.successors[1]
            case "s_load_dwordx4":
                need(args_at is None, "multiple argument reads")
                args_at = pc
            case "v_lshlrev_b32":
                shifted = True
                for i in active:
                    v0[i] = (v0[i] << inst.imm) & 0xffffffff
            case "s_waitcnt_lgkm0":
                if args_at is not None and not args_ready:
                    args_ready = True
                    dependencies.append({"issue": args_at, "wait": pc, "counter": "lgkm"})
            case "global_load_dword":
                if active:
                    need(args_ready, "s[0:3] not proven ready (lgkmcnt)")
                    need(load_at is None, "multiple loads")
                    load_at = pc
                    for i in active:
                        lanes[i]["src"] = v0[i]
            case "s_waitcnt_vm0":
                if load_at is not None and not data_ready:
                    data_ready = True
                    dependencies.append({"issue": load_at, "wait": pc, "counter": "vm"})
            case "global_store_dword":
                if active:
                    need(data_ready, "v1 not proven ready (vmcnt)")
                    need(store_at is None, "multiple stores")
                    store_at = pc
                    for i in active:
                        lanes[i]["dst"] = v0[i]
            case "s_endpgm":
                need(args_at is None or args_ready, "outstanding argument read")
                need(load_at is None or data_ready, "outstanding global read")
                nxt = None
            case "s_nop":
                pass
            case _:
                raise Unsupported(f"no transfer rule for {inst.op}")
        path.append({"pc": pc, "exec_after": f"0x{sum(1 << (i-start) for i in active):016x}", "next": nxt})
        if nxt is None:
            break
        pc = nxt

    return ({"wave": start//64, "path": path, "dependencies": dependencies,
             "load_pc": load_at, "store_pc": store_at}, list(lanes.values()))


def analyze(words, capacity=64):
    if capacity not in (64, 128):
        raise Unsupported("expected one or two full waves")
    code = decode(words)
    waves, lanes = [], []
    for start in range(0, capacity, 64):
        state, rows = wave(code, start)
        waves.append(state)
        lanes.extend(rows)

    # Recover an affine address only when it explains every participating lane.
    def formula(field):
        pairs = [(row["index"], row[field]) for row in lanes if row[field] is not None]
        if len(pairs) < 2:
            return None
        (i, a), (j, b) = pairs[:2]
        stride = (b-a) // (j-i)
        intercept = a - stride*i
        if all(intercept + stride*k == value for k, value in pairs):
            return {"byte_stride": stride, "intercept": intercept}
        return None

    return {"instructions": [dict(asdict(i), successors=i.successors) for i in code.values()],
            "waves": waves,
            "x_offset": formula("src"), "y_offset": formula("dst"), "lanes": lanes}


def difference(lanes, length):
    for row in lanes:
        i = row["index"]
        expected = 4*i if i < length else None
        for field in ("dst", "src"):
            if row[field] != expected:
                return dict(row, field=field, expected_offset=expected)
    return None
