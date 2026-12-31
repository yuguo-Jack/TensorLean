"""Reconstruct the dense forward and backward scalar slices from the
private disassemblies. Public input contains only numeric dependencies.
Control and MMAC events come from the two independently checked archives.
"""

from hashlib import sha256
from bisect import bisect_left
import re
import json
from pathlib import Path
from . import main_isa as m, control_archive as c, machine
import subprocess
from .capture import require

SCC = 128


def regs(arg):
    if arg in ("vcc", "exec"):
        b = 106 if arg == "vcc" else 126
        return {b, b + 1}
    mat = re.fullmatch(r"s(?:\[(\d+):(\d+)\]|(\d+))", arg)
    if not mat:
        return set()
    a, b, x = mat.groups()
    return set(range(int(a or x), int(b or x) + 1))


def decode(x):
    parts = x.split("//")[0].strip().split(None, 1)
    op = parts[0]
    args = parts[1].split(", ") if len(parts) > 1 else []
    d, r = set(), set()
    if op.startswith("s_cmp") or op.startswith("s_bitcmp"):
        d = {SCC}
        r = regs(args[0]) | regs(args[1])
    elif op.startswith("s_load"):
        d = regs(args[0])
        if int(args[2], 0):
            r = regs(args[1])
    elif op.startswith("s_cbranch"):
        r = {SCC} if "scc" in op else regs("vcc" if "vcc" in op else "exec")
    elif op.startswith("s_") and op not in c.TAGS and op not in ("s_waitcnt", "s_nop"):
        d = regs(args[0])
        for a in args[1:]:
            r |= regs(a)
        if op.startswith("s_cselect"):
            r.add(SCC)
        elif not op.startswith(("s_mul", "s_mov", "s_brev")):
            d.add(SCC)
        if "saveexec" in op:
            d |= regs("exec")
    elif op == "v_readfirstlane_b32":
        d = regs(args[0])
    elif op.startswith(("v_cmp", "v_add_co", "v_addc_co", "v_mad_u64")):
        d = regs(args[0 if "cmp" in op else 1])
    return d, r


def trace(code, active):
    parents = m.edges(code)
    effects = list(map(decode, code))
    live = [set() for _ in code]
    selected = {}
    before = [set() for _ in code]
    while True:
        change = False
        for i in reversed(range(len(code))):
            d, r = effects[i]
            need = live[i] & d
            wanted = live[i] - d
            if need or i in active:
                selected[i] = need
                wanted |= r
            before[i] = wanted
            for j in parents[i]:
                if not wanted <= live[j]:
                    live[j] |= wanted
                    change = True
        if not change:
            break
    return selected, [sum(1 << x for x in row) for row in before]


# These additional branches decide whether an argument comes directly
# from the ABI or is loaded through a pointer. The third dQ branch
# initializes the loop mask. Forward branch 749 consumes the join
# of -1 and 0 after 695, selecting exactly one normalization path.
EXTRA = ([20, 28, 36, 437, 749], [26, 34, 186, 191, 194, 202, 207, 210, 747],
         [24, 32, 183, 188, 191, 199, 204, 207, 369])


def densekeys(data):
    f, _, dk, dq = data["calls"][0]
    case = data["observations"]["cases"][0]
    require(
        case["name"] == "dense" and case["qs"] == case["ks"] == [128],
        "wrong dense launch",
    )
    return (f, dk, dq)


def action(line):
    op = line.split()[0]
    w, *ys = m.words(line)
    dst = w >> 16 & 127
    x = w & 255
    y = w >> 8 & 255
    if op.startswith("s_load"):
        return ["arg", w >> 6 & 127, 1 << (w >> 18 & 7), ys[0]]
    if op in ("s_mov_b32", "s_mov_b64"):
        return ["alu", 1 + int(op.endswith("64")), dst, x, 0]
    if op == "s_cmpk_gt_i32":
        return ["alu", 14, 0, dst, w % 65536]
    if op == "s_bitcmp1_b32":
        return ["alu", 20, 0, x, y]
    if op.startswith("s_cmp"):
        mode = {0x12: 4, 0x13: 5, 5: 12, 2: 13, 6: 16, 7: 17, 3: 18, 4: 19}[dst]
        return ["alu", mode, 0, x, y]
    mode = {
        0x8500: 3,
        0x8580: 15,
        0x8100: 6,
        0x8180: 7,
        0x8680: 8,
        0x8880: 21,
        0x8E00: 9,
        0x8F00: 10,
        0x9000: 11,
    }[w >> 16 & 0xFF80]
    return ["alu", mode, dst, x, y]


def critical(rows, n, extra):
    _, _, guards = c.compress(rows, n)
    return {i for i, _ in guards} | set(extra)


def extract(root, fixture):
    out = {}
    for key, extra in zip(densekeys(fixture), EXTRA):
        n = fixture["functions"][key]["instructions"]
        code = m.bind((root / f"main-{key}.asm").read_text(), key, n)
        rows = c.extract(code)
        active = critical(rows, n, extra)
        picks, _ = trace(code, active)
        out[key] = [[i, *action(code[i])] for i in sorted(picks) if i not in active]
    return out


def program(key, extra, records, fixture, main):
    rows = c.archive()[key]
    active = critical(rows, fixture["functions"][key]["instructions"], extra)
    pcs = {step[0] for _, chain in main[key]["chains"] for step in chain}
    desc = {i: ["matrix"] for i in pcs}
    for i, a, v, d in evidence("stores", STORES)[key]:
        require(
            i not in desc
            and all(type(x) is int and 0 <= x < 65536 for x in (i, a, v, d)),
            "bad store fields",
        )
        desc[i] = ["store", a, v, d]
    # First full LGKM wait in the entry block. Matched against the word by Lean.
    desc[dict(zip(densekeys(fixture), (16, 23, 22)))[key]] = ["ready"]
    for i, op, *args in records[key]:
        require(
            i not in desc
            and op in ("alu", "arg")
            and all(type(x) is int and 0 <= x <= 65535 for x in [i, *args]),
            "bad definition",
        )
        desc[i] = [op, *args]
    ids = sorted(set(desc) | {i for i, _, _ in rows})
    for i, tag, dst in rows:
        require(i not in desc, "colliding events")
        j = bisect_left(ids, dst)
        if tag < 2:
            desc[i] = ["stop" if tag == 0 else "sync"]
        elif tag == 2:
            desc[i] = ["go", j]
        elif i in active:
            desc[i] = ["test", tag + 1, j]
        else:
            desc[i] = ["fork", j]
    return [[i, *desc[i]] for i in ids]


def decl(i, program):
    return (
        f"def dense{i} : Program := #["
        + ",".join(
            "⟨" + str(pc) + ",." + op + "".join(" " + str(x) for x in xs) + "⟩"
            for pc, op, *xs in program
        )
        + "]"
    )


def programs(records, fixture):
    main = m.archive()
    return [
        program(key, extra, records, fixture, main)
        for key, extra in zip(densekeys(fixture), EXTRA)
    ]


DATA = Path(__file__).resolve().parents[1] / "tests/attention_dense.json"
DIGEST = "bf52f51b10f2018d5dea767af5dc79fa7bfb0e22dfc766eb8cb0cd94727fc074"


LAUNCH = "1db925d33f6bab492557fc87f9f088b02740e0efaf87f7308eb245df9e583824"
STORES = "149b8b8c825c27326c89d2441e941dc19e5a4672f44b0855096b25717fd6db05"


def evidence(name, digest):
    raw = DATA.with_name("attention_" + name + ".json").read_bytes()
    require(sha256(raw).hexdigest() == digest, "changed dense " + name)
    return json.loads(raw)


def launches(fixture):
    records = evidence("launch", LAUNCH)
    keys = fixture["calls"][0]
    require(records.keys() == set(keys), "wrong dispatch inventory")
    for key, grid in zip(
        keys, ([2, 2, 1], [1, 1, 2], [2, 2, 1], [1, 2, 1]), strict=True
    ):
        expected = dict(grid=grid, block=[256, 1, 1], lengths=[128, 128], null=[1, 1, 1])
        # Ratio, layout flags, lengths, statistics predicates and alignment,
        # stride and non-aliasing flags for the four input roles.
        extras = [
            [1, 0, 256, 0, 1, 15, 15, 15, 0],
            None,
            [1, 0, 128, 0, 15, 31, 31, 31, 31],
            [1, 0, 128, 0, 15, 15, 15, 15, 15],
        ][keys.index(key)]
        if extras is not None:
            expected["inputs"] = extras
        require(
            records[key] == expected,
            "unexpected ABI",
        )
    return records


def archive():
    raw = DATA.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "wrong dense projection")
    return json.loads(raw)


def schedule(i, p):
    # A proposed trace, independently checked against all choices in Lean.
    static = [(pc, op == "matrix") for pc, op, *_ in p if op in ("matrix", "sync")]
    trace = static + ([] if i == 0 else static[i - 1 :])
    sites = [pc for pc, op, *_ in p if op == "store"]
    # PC 875 (forward) has an EXEC-dependent bypass. Store PCs only
    # assert instruction issue, not the number of active lanes.
    allowed = [sites, sites[1:]] if i == 0 else [sites]
    return trace, allowed


def source(fixture):
    records = archive()
    keys = densekeys(fixture)
    require(set(keys) == records.keys(), "wrong dense kernels")
    lines = [
        "import Hcu.Check.Output",
        "open Hcu.Attention",
        "open Hcu.Attention.Dense",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 16000000",
    ]
    configs = launches(fixture)
    checks = []
    claims = []
    proofs = []
    stats = {}
    for i, p in enumerate(programs(records, fixture)):
        key = keys[i]
        lines.extend(["-- " + key, decl(i, p)])
        trace, allowed = schedule(i, p)
        lines.append(f"def events{i} : List Event := " + str(trace).lower())
        groups = list(range(configs[key]["grid"][0]))
        lines.append(f"def stores{i} : List (List Nat) := " + str(allowed))
        stats[key] = dict(
            groups=groups,
            launch=configs[key],
            stores=allowed,
            early_exit=[1] if i == 1 else [],
            definitions=len(records[key]),
            free=sum(r[1] == "fork" for r in p),
            barriers=[pc for pc, matrix in trace if not matrix],
            mmac=sum(matrix for pc, matrix in trace),
        )
        for group in groups:
            idle = group in stats[key]["early_exit"]
            expected = "[] [[]]" if idle else f"events{i} stores{i}"
            chk = f"check dense{i} {expected} 512 (initial {group})"
            goal = f"GroupTotal dense{i} {group} 512 {expected}"
            if not idle:
                chk = f"({chk} && Placement.ready dense{i} {i} stores{i})"
                goal = f"({goal} ∧ Placement.Placed dense{i} {i} {group} 512 events{i})"
            lemma = "groupTotal" if idle else f"Placement.certify (kind := {i})"
            proofs.append(f"{lemma} h{len(checks)}")
            checks.append(chk)
            claims.append(goal)
    claims.append("Output.Complete dense0 dense1 dense2 512")
    proofs.append("Output.certify h0 h1 h2 h4")
    goal = " ∧\n    ".join(claims)
    lines.extend(
        [
            "def accepted : Bool := " + " &&\n    ".join(checks),
            "theorem sound (h : accepted = true) : " + goal + " := by",
            "  simp only [accepted,Bool.and_eq_true] at h",
            "  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := h",
            "  exact ⟨" + ",".join(proofs) + "⟩",
            "#print axioms sound",
            "theorem result : " + goal + " := sound (by native_decide)",
            "#print axioms result",
        ]
    )
    return "\n".join(lines) + "\n", stats


def certificate(fixture):
    src, stats = source(fixture)
    proc = subprocess.run(
        machine.backend(),
        input=src,
        capture_output=True,
        encoding="utf8",
        cwd=machine.ROOT,
        timeout=120,
    )
    require(
        proc.returncode == 0,
        "dense proof failure: " + (proc.stdout + proc.stderr)[:540],
    )
    sound, closed = machine.dependencies(proc.stdout)
    return src.encode(), dict(
        functions=stats,
        launch_sha256=LAUNCH,
        stores_sha256=STORES,
        fixture=DIGEST,
        proof=sha256(src.encode()).hexdigest(),
        soundness_axioms=sound,
        closed_instance_axioms=closed,
        scope="Dense Lq=Lk=128: termination and exact per-wave barrier/MMAC order and possible store PC lists with unique byte ownership across all four output grids under the projected address formula plus work-group progress in the scalar control projection for arbitrary unselected decisions",
        requires="public scalar projection, non-varlen ABI, full entry EXEC, LGKM wait semantics, SGPR head bases, row stride of 128 elements, lane formula, enabled lanes and disjoint nonwrapping buffers for memory interpretation, compiler and runtime for closed evaluation",
    )
