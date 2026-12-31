"""Project the 12 observed gfx938 FA main functions into MMAC def-use chains.

Never install or execute a captured binary. The public archive contains
dependencies, not the shared object or disassembly. Only the local export
can check the full bytes, instruction fields and control-flow projection.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from .capture import require
from .attention import FAMILIES
from .pipeline import check_lean

DATA = Path(__file__).resolve().parents[1] / "tests/attention_main.json"
DIGEST = "1c530e785201ac0af2e30e63bcf676aec7129e87144303bf9873d8bc6228ed06"

BRANCH = {
    name: 0xBF82 + i + (i > 0)
    for i, name in enumerate(
        (
            "s_branch",
            "s_cbranch_scc0",
            "s_cbranch_scc1",
            "s_cbranch_vccz",
            "s_cbranch_vccnz",
            "s_cbranch_execz",
            "s_cbranch_execnz",
        )
    )
}
DIRECT = "ds_read_b128"
TRANS = "ds_read_m32x16_b16_alt"
PACK = {"bf16": "v_cvt_pk_bf16_f32", "f16": "v_cvt_pkrtz_f16_f32"}


def words(x):
    return [int(w, 16) for w in x.split("//")[1].split(":")[1].split("<")[0].split()]


def bind(text, key, count):
    lines = [s.strip() for s in text.splitlines() if "//" in s][:count]
    require(len(lines) == count, "short disassembly")
    base = int(lines[0].split("//")[1].split(":")[0], 16)
    buf = bytearray()
    for line in lines:
        pc = int(line.split("//")[1].split(":")[0], 16)
        require(pc == base + len(buf), "gap in main kernel")
        for word in words(line):
            buf.extend(word.to_bytes(4, "little"))
    require(sha256(buf).hexdigest() == key, "wrong function bytes")
    return lines


def instr(x):
    # Destination widths are taken from DTK register ranges. A direct
    # buffer load to LDS reads its operand and writes no VGPR.
    text, xx = x.split("//")
    op, *rest = text.split(None, 1)
    args = rest[0].split(", ") if rest else []

    def regs(arg):
        match = re.match(r"^-?v(?:\[(\d+):(\d+)\]|(\d+))", arg.strip())
        if not match:
            return []
        a, b, c = match.groups()
        return list(range(int(a or c), int(b or c) + 1))

    dst, src = [], []
    if op.startswith("s_") or not args:
        pass
    elif op.startswith("global_store"):
        src = [r for a in args for r in regs(a)]
    elif "lds" in text and "buffer_load" in op:
        src = regs(args[0])
    else:
        dst = regs(args[0])
        src = [r for a in args[1:] for r in regs(a)]
    return op, dst, src


def edges(code):
    by = {int(s.split("//")[1].split(":")[0], 16): j for j, s in enumerate(code)}
    parents = [[] for _ in code]
    for pc, i in by.items():
        op = code[i].split()[0]
        if op not in ["s_branch", "s_endpgm"]:
            parents[i + 1].append(i)
        if "branch" in op:
            require(
                BRANCH.get(op) == words(code[i])[0] >> 16,
                "unsupported control transfer",
            )
            off = int(code[i].split("//")[1].split(":")[1].split()[0], 16) & 65535
            j = by[pc + 4 + 4 * (off - 65536 if off >= 32768 else off)]
            parents[j].append(i)
    reached = {0}
    for i in range(len(code)):
        if i in reached or reached.intersection(parents[i]):
            reached.add(i)
    # Some entries jump over a loop body on their first visit.
    more = True
    while more:
        size = len(reached)
        for i, ps in enumerate(parents):
            if reached.intersection(ps):
                reached.add(i)
        more = len(reached) > size
    require(len(reached) == len(code), "unreachable instructions")
    return parents


def writers(j, r, parents, decoded):
    results = set()
    seen = set()
    stack = [j]
    while stack:
        k = stack.pop()
        if k in seen:
            continue
        seen.add(k)
        if k == 0:
            results.add(-1)
        for i in parents[k]:
            if r in decoded[i][1]:
                results.add(i)
            else:
                stack.append(i)
    return results


def witness(v, j, parents, dc, code):
    later = 0
    for k in range(v + 1, j):
        if parents[k] != [k - 1]:
            return None
        if dc[k][0].startswith("ds_"):
            later += 1
        if dc[k][0] == "s_waitcnt":
            m = re.search(r"lgkmcnt\((\d+)\)", code[k])
            if m and int(m[1]) <= later:
                return (k, later, int(m[1]))
    return None


def vm_ready(j, r, parents, dc, code):
    """Backward must analysis. Remaining budget counts the additional
    newer VM operations needed before the reaching load. None means
    that no wait has been seen. Explore joins and backedges to a fixpoint.
    """
    work = [(j, None)]
    seen = set()
    while work:
        k, need = work.pop()
        if (k, need) in seen:
            continue
        seen.add((k, need))
        for i in parents[k]:
            op, dst, _ = dc[i]
            if r in dst:
                if op.startswith("global_load") and need != 0:
                    return False
                continue
            left = need
            if op == "s_waitcnt":
                m = re.search(r"vmcnt\((\d+)\)", code[i])
                if m:
                    left = int(m[1]) if need is None else min(need, int(m[1]))
            elif left and op.startswith(("global_load", "buffer_load")):
                left -= 1
            if left != 0:
                work.append((i, left))
    return True


def step(j, parents, dc, code, dtype):
    op, dst, src = dc[j]
    require(op == "v_mmac_f32_16x16x16_" + dtype and len(src) == 8, "MMAC type")
    d, a, b, c = dst[0], src[0], src[2], src[4]
    require(
        dst == list(range(d, d + 4)) and src == [a, a + 1, b, b + 1, *range(c, c + 4)],
        "MMAC shape",
    )
    tag = 0xFFD40000 if dtype == "bf16" else 0xFFD00000
    operands = (256 + a) | ((256 + b) << 9) | ((256 + c) << 18)
    require(words(code[j]) == [tag + d, operands], "MMAC word/operand disagreement")
    # The entire C tuple must come from one prior MMAC or be a chain seed.
    origins = [writers(j, r, parents, dc) for r in range(c, c + 4)]
    require(all(w and -1 not in w for w in origins), "unbound seed")
    preds = [
        i for w in origins if len(w) == 1 for i in w if dc[i][0].startswith("v_mmac")
    ]
    parent = None
    if preds:
        parent = preds[0]
        require(
            parent < j
            and all(w == {parent} for w in origins)
            and dc[parent][1] == src[4:],
            "split or aliased accumulator",
        )
    bs = writers(j, b, parents, dc)
    require(
        len(bs) == 1 and bs == writers(j, b + 1, parents, dc) and -1 not in bs,
        "ambiguous LDS",
    )
    (v,) = bs
    read, regs, _ = dc[v]
    require(
        read in (DIRECT, TRANS) and len(regs) == 4 and b - regs[0] in (0, 2),
        "B fragment",
    )
    w0, w1 = words(code[v])
    require(
        w0 >> 16 == (0xD9FE if read == DIRECT else 0xD9F0) and w1 >> 24 == regs[0],
        "LDS word/operand disagreement",
    )
    event = witness(v, j, parents, dc, code)
    require(event is not None, "missing dominating LG wait")
    wait, later, limit = event
    require(
        words(code[wait])[0] >> 16 == 0xBF8C
        and words(code[wait])[0] >> 8 & 15 == limit,
        "wrong LG wait immediate",
    )
    pair = []
    for r in (a, a + 1):
        ws = writers(j, r, parents, dc)
        require(ws and -1 not in ws, "unbound A fragment")
        kind = "global_load_dwordx4" if read == DIRECT else PACK[dtype]
        main = [i for i in ws if dc[i][0] == kind]
        require(
            len(main) == 1
            and all(
                i in main or (read == DIRECT and dc[i][0].startswith("v_mov_"))
                for i in ws
            ),
            "A source kind",
        )
        if read == DIRECT:
            require(vm_ready(j, r, parents, dc, code), f"VM wait at {j} r={r}")
        pair.append(main[0])
    return parent, read == TRANS, [j, d, a, b, c, *pair, v, regs[0], wait, later, limit]


def flows(parents, dc, dtype, chains, code):
    """One producer per value inside the projected slice. Conditional
    row masking before FMA remains an explicit input to the proof."""

    def producer(pc, r):
        reaching = writers(pc, r, parents, dc)
        require(
            len(reaching) == 1 and -1 not in reaching, "ambiguous nonlinear operand"
        )
        (j,) = reaching
        op, dst, src = dc[j]
        return op, j, dst, src

    records = []
    ends = {steps[-1][0] for mode, steps in chains if not mode}
    for pc, (op, dst, regs) in enumerate(dc):
        if op != PACK[dtype]:
            continue
        require(len(dst) == 1 and len(regs) == 2, "unexpected pack shape")
        for half, r in enumerate(regs):
            op, j, _, inputs = producer(pc, r)
            tail = [0] * 10
            if op == "v_mul_f32_e32":
                require(len(inputs) == 2, "not a binary mul")
                left, right = inputs
                sub, u, _, args = producer(j, left)
                require(sub == "v_sub_f32_e32" and len(args) == 2, "expected dP-delta")
                dp, delta = args
                dot, mm, _, _ = producer(u, dp)
                load, g, _, _ = producer(u, delta)
                require(
                    dot.startswith("v_mmac")
                    and mm in ends
                    and load in ("global_load_dwordx4", "global_load_dword"),
                    "dP/delta source",
                )
                require(vm_ready(u, delta, parents, dc, code), "pending row correction")
                tail = [u, dp, delta, left, j, left, right, r, mm, g]
                op, j, _, inputs = producer(j, right)
                prob = right
            else:
                prob = r
            require(op == "v_exp_f32_e32" and len(inputs) == 1, "missing EXP2")
            arg = inputs[0]
            op, v, z, fma = producer(j, arg)
            require(
                op == "v_pk_fma_f32" and len(z) == 2 and len(fma) == 6,
                "missing scaled score pair",
            )
            k = z.index(arg)
            records.append(
                [
                    pc,
                    dst[0],
                    half,
                    r,
                    v,
                    fma[k],
                    fma[k + 2],
                    fma[k + 4],
                    z[k],
                    j,
                    arg,
                    prob,
                    *tail,
                ]
            )
    require(
        {row[0] for row in records}
        == {
            step[i] for mode, steps in chains if mode for step in steps for i in (5, 6)
        },
        "unconsumed or missing pack",
    )
    return records


def analyze(code, dtype):
    parents = edges(code)
    dc = list(map(instr, code))
    steps = {
        i: step(i, parents, dc, code, dtype)
        for i, x in enumerate(dc)
        if x[0].startswith("v_mmac")
    }
    chains = []
    for end in sorted(set(steps) - {p for p, _, _ in steps.values()}):
        trail = []
        i = end
        while i is not None:
            prev, trans, row = steps[i]
            require(trans == steps[end][1], "mixed B routes")
            trail.append(row)
            i = prev
        chains.append([int(trans), trail[::-1]])
    return dict(
        dtype=dtype,
        chains=chains,
        flows=flows(parents, dc, dtype, chains, code),
        mmac=len(steps),
        branches=sum("branch" in op for op, _, _ in dc),
        text=sha256(
            "\n".join(x.split("//")[0].strip() for x in code).encode()
        ).hexdigest(),
    )


def project(root, fixture):
    out = {}
    for key, meta in fixture["functions"].items():
        if meta["family"] == FAMILIES[1]:
            continue
        text = (root / f"main-{key}.asm").read_text()
        code = bind(text, key, meta["instructions"])
        dtype = "f16" if any("16x16x16_f16" in x for x in code) else "bf16"
        out[key] = analyze(code, dtype)
    return out


def archive():
    raw = DATA.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "unexpected main projection")
    return json.loads(raw)


def proof(records, fixture):
    keys = {k for k, v in fixture["functions"].items() if v["family"] != FAMILIES[1]}
    require(len(keys) == 12 and records.keys() == keys, "missing main kernels")
    lines = [
        "import Hcu.Check.Flow",
        "open Hcu.Attention",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 30000000",
    ]
    claims = []
    proofs = []
    totals = Counter()
    for ident, key in enumerate(sorted(keys)):
        spec = fixture["functions"][key]
        launch = [i for i, v in enumerate(fixture["calls"]) if key in v]
        d = records[key]
        require(d["dtype"] == ("f16" if launch == [4] else "bf16"), "wrong precision")
        count = spec["instructions"]
        heads = set()
        seen = {}
        lengths = Counter()
        body = []
        for mode, steps in d["chains"]:
            depth = 4 if mode or launch != [1] else 8
            require(
                type(mode) is int and mode in (0, 1) and len(steps) == depth,
                "wrong depth",
            )
            rendered = []
            for row in steps:
                require(
                    len(row) == 12
                    and all(type(x) is int and 0 <= x < count for x in row),
                    "malformed event",
                )
                pc = row[0]
                require(seen.setdefault(pc, row) == row, "inconsistent shared prefix")
                rendered.append("⟨" + ",".join(map(str, row)) + "⟩")
            end = steps[-1][0]
            require(end not in heads, "duplicate chain")
            heads.add(end)
            lengths[mode] += 1
            flag = "true" if mode else "false"
            body.append(f"⟨{depth},{flag},{steps[0][4]},[" + ",".join(rendered) + "]⟩")
            totals["chains"] += 1
            totals["events"] += depth
        require(
            len(seen) == d["mmac"] and lengths[0] and lengths[1],
            "incomplete MMAC coverage",
        )
        totals["mmac"] += len(seen)
        totals["branches"] += d["branches"]
        totals["instructions"] += count
        lines.append("-- " + key)
        name = "program" + str(ident)
        lines.append(f"def {name} : List Chain := [\n" + ",\n".join(body) + "]")
        lines.append(
            f"theorem ok{ident} : {name}.all valid = true := by decide +kernel"
        )
        claims.append(f"(∀ q ∈ {name}, Contracts q)")
        proofs.append(f"certified ok{ident}")
        fname = "paths" + str(ident)
        flow = []
        for row in d["flows"]:
            require(
                len(row) == 22 and all(type(x) is int and 0 <= x < count for x in row),
                "malformed packed dataflow",
            )
            flow.append("⟨" + ",".join(map(str, row)) + "⟩")
            totals["gradient" if row[16] else "probability"] += 1
        lines.append(f"def {fname} : List Flow := [\n" + ",\n".join(flow) + "]")
        lines.append(
            f"theorem ready{ident} : supplied {fname} {name} = true := by decide +kernel"
        )
        claims.append(f"Connected {fname} {name}")
        proofs.append(f"connect ready{ident}")
    lines.append(
        "theorem result : "
        + " ∧\n    ".join(claims)
        + " :=\n  ⟨"
        + ",".join(proofs)
        + "⟩"
    )
    lines.append("#print axioms result")
    return "\n".join(lines) + "\n", dict(totals)


def certificate(fixture):
    src, stats = proof(archive(), fixture)
    return src.encode(), dict(
        **stats,
        fixture=DIGEST,
        proof=sha256(src.encode()).hexdigest(),
        axioms=check_lean(src),
        scope="projected MMAC chains, per-lane ideal products, B queue retirement and nonlinear P and dS producer slices",
        requires=[
            "trusted CFG, def-use and wait witnesses from DTK extraction",
            "full-wave chain entry, snapshots of A and B, preserved accumulator edges",
            "wave64 register layout, serialized ideal arithmetic and issue-order LDS completion",
            "loop seeds, mask predicates, load addresses, softmax and output stores not discharged",
        ],
    )


def fold_source():
    """Use the same definitions for independent adapter and concrete proofs."""
    root = DATA.parents[1] / "integration"
    template = (root / "Dense.lean").read_text(encoding="utf8")
    attention = (root / "Attention.lean").read_text(encoding="utf8")
    marker = "-- Insert Attention.lean here."
    require(template.count(marker) == 1, "missing dense integration marker")
    return template.replace(marker, attention)


def chain_source():
    root = DATA.parents[1] / "integration"
    dot = (root / "Dot.lean").read_text(encoding="utf8")
    chain = (root / "Chain.lean").read_text(encoding="utf8")
    tree = (root / "DotTree.lean").read_text(encoding="utf8")
    transfer = (root / "Transfer.lean").read_text(encoding="utf8")
    wide = (root / "WideDot.lean").read_text(encoding="utf8")
    handoff = (root / "WideTransfer.lean").read_text(encoding="utf8")
    word = (root / "Word.lean").read_text(encoding="utf8")
    scheduled = (root / "ScheduledDot.lean").read_text(encoding="utf8")
    log_stat = (root / "LogStatistic.lean").read_text(encoding="utf8")
    gradient = (root / "ScheduledGradient.lean").read_text(encoding="utf8")
    probability = (root / "QueryProbability.lean").read_text(encoding="utf8")
    kv_probability = (root / "KVProbability.lean").read_text(encoding="utf8")
    logit = (root / "LogitCost.lean").read_text(encoding="utf8")
    selected = (root / "SelectedCost.lean").read_text(encoding="utf8")
    direct = (root / "DirectCost.lean").read_text(encoding="utf8")
    gain = (root / "GainScore.lean").read_text(encoding="utf8")
    return ("import Hcu.Check.NormalPath\nimport Hcu.Check.KBiasFault\nimport Hcu.Check.Gain\n"
            "import Hcu.Check.KVLink\nimport Mathlib.Analysis.Complex.ExponentialBounds\nimport Mathlib.Tactic.Linarith\n"
            "import Hcu.Check.OutputGrid\nimport Reconstruct.Numerics.StandardModel\n"
            "import Spec.Numerics.FloatFormat\nimport Hcu.Check.CausalTail\n" + fold_source() + "\n"
            + re.sub(r"^import .*?$", "", dot, flags=re.M) + "\n" + chain + "\n" + transfer + "\n" + wide + "\n" + tree + "\n" + handoff
            + "\n" + word + "\n" + scheduled + "\n" + log_stat + "\n" + gradient + "\n" + probability + "\n" + kv_probability
            + "\n" + gain + "\n" + direct + "\n" + logit + "\n" + selected)


def loading(rows, record):
    """Propose a direct-operand policy. Lean checks the words, mask
    obligations and actual paths independently of this classification."""
    from . import reconverge

    direct = [s for trans, steps in record["chains"] if not trans for s in steps]
    loads = sorted({s[5] for s in direct})
    require(loads, "missing direct operand")
    labels = reconverge.tag(rows, edges(rows))
    if all(labels[i] == {-1} for i in loads):
        mode = ".full"
    elif loads == [356, 357, 358, 359] and words(rows[292]) == [0x7D868425]:
        mode = ".split"
    elif len(loads) == 2 and loads[1] == loads[0] + 1 and loads[0] >= 39:
        pc = loads[0] - 39
        cmp = words(rows[pc])
        require(len(cmp) == 2 and cmp[0] == 0xD0C40000, "unrecognized load gate")
        saved = (words(rows[pc+1])[0] >> 16) & 127
        arg = words(rows[loads[0]])[1]
        gate = [pc, arg >> 24, arg & 255, saved, cmp[1] & 255, (cmp[1] >> 9) & 255]
        mode = "(.guarded ⟨" + ",".join(map(str, gate)) + "⟩)"
    else:
        mode = ".cleared"
    n = sum(len(steps) for _, steps in record["chains"])
    count = 6*n + 3*len(record["chains"]) + (0 if mode in (".full", ".split") else 2*len(direct))
    return mode, dict(policy=mode, demands=count, chains=len(record["chains"]), steps=n,
                      matrix_pcs=record["mmac"])


def with_words(root, fixture, *, upstream=False, dot_root=None, wide_dot=False):
    """Check the private code in memory only. No vendor words in the archive."""
    from . import control_archive, delta, dense, machine, payload, queue_age, reconverge, synchrony
    import os
    import subprocess

    require(not wide_dot or dot_root is not None, "wide dot requires a dot root")
    data = archive()
    require(project(root, fixture) == data, "fresh projection differs")
    pairs = payload.archive()
    scalar = dense.archive()
    require(dense.extract(root, fixture) == scalar, "changed scalar control projection")
    slices = dense.programs(scalar, fixture)
    dense_keys = dense.densekeys(fixture)
    projection, _ = proof(data, fixture)
    lines = [
        "import Hcu.Check.Exec",
        "import Hcu.Check.Pack",
        "import Hcu.Check.WidePack",
        "import Hcu.Check.CausalTail",
        "import Hcu.Check.CausalGrad",
        "import Hcu.Check.CausalGrid",
        "import Hcu.Check.CausalPath",
        "import Hcu.Check.CausalChoice",
        "import Hcu.Check.CausalK",
        "import Hcu.Check.CausalSource",
        "import Hcu.Check.CausalFlow",
        "import Hcu.Check.DynamicChain",
        "import Hcu.Check.Accumulator",
        "import Hcu.Check.StoreValue",
        "import Hcu.Check.MaskTrace",
        "import Hcu.Check.BarrierFault",
        "import Hcu.Check.OutputGrid",
        "import Hcu.Check.NormalPath",
        "import Hcu.Check.QueryStats",
        "import Hcu.Check.KVStats",
        "import Hcu.Check.DeltaUse",
        "import Hcu.Check.QBias",
        "import Hcu.Check.KBiasFault",
        "import Hcu.Check.Gain",
        "import Hcu.Check.KVLink",
        "import Hcu.Check.StoreJoin",
        "import Hcu.Check.LSE",
        "import Hcu.Check.Wide",
        "import Hcu.Check.DotGrid",
        "import Hcu.Check.DotWait",
        "import Hcu.Check.QueueAge",
        "import Hcu.Check.Reconverge",
        "open Hcu.Attention.Dense",
        "open Hcu.Attention",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 80000000",
    ]
    # Include just the two typed numeric lists for each specialization.
    for section in projection.split("\ndef ")[1:]:
        name, body = section.split(" : ", 1)
        require(
            name.startswith(("paths", "program")), "unexpected generated definition"
        )
        lines.append(f"def {name} : " + body.split("\ntheorem ")[0])
    claims = []
    goals = []
    terms = []
    controls = control_archive.archive()
    conditions = {}
    masks = {}
    wide_packing = {}
    cells = {}
    sources = {}
    fwd, _, dkv, dq = fixture["calls"][1]
    # Normalize with either a scalar-vector or a packed multiply. Both
    # forward images save an all-ones mask across the first branch.
    normalizers = {dense_keys[0]: (695, 748, 779), fwd: (1429, 1498, 1537)}
    full_at = {
        fwd: (226, 231, 234, 237, 291, 1566, 1569, 1572, 1575, 1582, 1588, 1590, 1597,
              1611, 1612, 1613, 1614, 1615, 1637),
        dkv: (425, 429, 433, 437, 745, 750, 1798, 2377, 2389, 2393, 2401, 2653, 2658, 3687),
        dq: (2, 400, 404, 408, 497, 530, 542, 558, 1610, 1639, 1640, 1751,
             2319, 2323, 2327, 2410, 2421, 2445, 2450, 3493, 3507, 3508, 3615),
    }
    queue_stats = {}
    delta_inputs = {}
    pattern = "h0"
    for i, key in enumerate(sorted(data)):
        size = fixture["functions"][key]["instructions"]
        text = (root / f"main-{key}.asm").read_text()
        program = []
        rows = bind(text, key, size)
        labels, conditions[key] = synchrony.schedule(rows, edges(rows))
        require(
            control_archive.extract(rows) == controls[key],
            "private control flow mismatch",
        )
        _, _, cut = control_archive.compress(controls[key], size)
        require(
            list(map(tuple, cut)) == conditions[key]["guards"], "branch cut mismatch"
        )
        require(all(0 <= d < 65536 for _, d in labels), "oversized region")
        compact = [(k << 16) + d for k, d in labels]
        lines.append(
            f"def labels{i} : Sync.Labels := (#{compact} : Array Nat).map (fun x => (x/65536,x%65536))"
        )
        for line in rows:
            first, *hi = words(line)
            require(len(hi) <= 1, "unsupported row width")
            program.append(first + ((hi[0] + 1) << 32 if hi else 0))
        bf = "true" if data[key]["dtype"] == "bf16" else "false"
        lines.append(f"def code{i} : Raw.Code := #{program}")
        params = f"code{i} {bf} program{i} paths{i}"
        pair = f"Raw.bound {params} && Sync.accepts code{i} labels{i}"
        checked = f"Raw.Checked {params} ∧ Sync.Checked code{i} labels{i}"
        if key in dense_keys:
            ix = dense_keys.index(key)
            active = dense.critical(controls[key], size, dense.EXTRA[ix])
            _, live = dense.trace(rows, active)
            lines.append(dense.decl(ix, slices[ix]))
            routes = payload.routes(rows)
            require(routes == pairs[key], "different epilogue register sources")
            lines.append(payload.decl(ix, routes))
            # The three epilogue cuts are straight-line slices, except for
            # the optional LSE path. All paths rejoin at instruction 876.
            parents = edges(rows)
            first, last = [(779, 919), (1071, 1345), (822, 969)][ix]
            for j in range(first + 1, last):
                if ix == 0 and 801 <= j <= 876:
                    require(
                        all(800 <= a < j for a in parents[j])
                        and not (dense.decode(rows[j])[0] & {2, 3, 9, 11})
                        and not (set(instr(rows[j])[1]) & {43, 44}),
                        "LSE path clobbers a live output register or leaves the slice",
                    )
                else:
                    require(parents[j] == [j - 1], "extra entry into address slice")
            lines.append(f"def live{i} : Array Nat := #{live}")
            ok = f"Dense.protectedFlow code{i} dense{ix} live{i}"
            shape = f"Placement.shape code{i} {ix}"
            mask = f"code{i} {str(ix == 0).lower()}"
            # Flip a high-word source or pair selection in a copy of the
            # private words, after binding the original to its digest.
            pc, bit = [(898, 1), (1274, 512), (824, 60 << 8)][ix]
            mutated = f"(code{i}.set! {pc} (code{i}[{pc}]! ^^^ {bit})) {ix}"
            # Change the kernarg byte offset and the selector for tid >> 3
            # independently. Neither edit touches the epilogue itself.
            entry = f"code{i} dense{ix} {ix}"
            ptr, shift = [(4, 246), (15, 353), (15, 366)][ix]
            bad = [f"!Address.accepts {mutated}"]
            # Select a different final accumulator slot for one half.
            wrong_value = [(880, 1), (1142, 512), (872, 512)][ix]
            # Perturb one reduction source and a nonterminal MMAC's
            # accumulator. Keep all final MMACs and store words intact.
            interior = [(408, 418), (799, 1009), (758, 772)][ix]
            edits = [(ptr, 8 << 32), (shift, 1), wrong_value,
                     (interior[0], 1 << 50), (interior[1], 2 << 32)]
            if ix == 0:
                # Prior max, XOR peer selection, exchange wait, exp input.
                edits += [(328, 1 << 41), (334, 48), (348, 256), (572, 1)]
                # FMA source, repeated addend, missing correction, wrong
                # sink exponent and wrong last XOR exchange.
                edits += [(361, 2 << 32), (472, 2 << 32), (589, 1),
                          (718, 1), (755, 2 << 32)]
            # Provenance, independent of final store and accumulator routing.
            # Perturb a global displacement, direct/transpose LDS stripes,
            # BF16 pack source and one backward statistic or derivative.
            first, direct, trans, pack = [
                (138, 280, 395, 385), (285, 548, 782, 759), (278, 491, 741, 723)
            ][ix]
            edits += [(first, 64), (direct, 1024), (trans, 1024), (pack, 1 << 41)]
            if ix == 1:
                edits += [(748, 64), (608, 64), (605, 512), (907, 512), (965, 1)]
            if ix == 2:
                edits += [(297, 256), (299, 256), (422, 512), (659, 512), (706, 1)]
            # M0 shift and byte address mask, buffer source, wait bounds,
            # consumer release before second-generation overwrite.
            m0, lane, buf, vm, lg, barrier = [
                (227, 148, 239, 278, 289, 320),
                (329, 322, 343, 546, 554, 601),
                (335, 310, 346, 489, 497, 544),
            ][ix]
            edits += [(m0, 256), (lane, 16 << 32), (buf, 1 << 32),
                      (vm, 4 if ix == 2 else 2), (lg, 1024), (barrier, 10 << 16)]
            # Change the direct-panel pointer origin, lane/head selection,
            # high carry word, and tile displacement independently.
            edits += [
                [(0, 8 << 32), (103, 16), (130, 1), (119, 1)],
                [(22, 8 << 32), (117, 1), (265, 1), (273, 256)],
                [(20, 8 << 32), (255, 16), (253, 1), (270, 256)],
            ][ix]
            if ix:
                # Layout flag comparison, LSE/Delta pointer and row index.
                edits += [(168, 256)] + [
                    [(259, 1), (455, 1), (754, 64 << 32), (242, 4)],
                    [(244, 1), (293, 1), (288, 256), (292, 1)],
                ][ix-1]
            # Independently alter row/column fields, descriptor mode,
            # second-tile base, vector packing and scalar lane group.
            edits += [
                [(157, 4), (222, 1 << 32), (442, 1), (243, 1 << 41), (259, 64 << 32)],
                [(318, 4), (326, 1 << 32), (1049, 1), (350, 1 << 41), (366, 64 << 32)],
                [(306, 4), (333, 1 << 32), (800, 1), (409, 1 << 41), (417, 64 << 32)],
            ][ix]
            if ix == 0:
                # LSE producer: pointer, flags, row, both log arms, mask,
                # high carries and the final value and store displacement.
                edits += [
                    (11, 8 << 32), (18, 1 << 32), (46, 256), (103, 1),
                    (717, 1 << 32), (728, 1), (736, 1 << 32), (741, 1),
                    (752, 1 << 32), (764, 1 << 32), (766, 1), (771, 1 << 32),
                    (776, 1), (778, 1 << 32), (801, 2), (842, 1),
                    (851, 1), (852, 1), (853, 1 << 32), (854, 1), (855, 1),
                    (860, 1), (863, 1), (866, 1), (869, 1 << 32), (871, 1),
                    (873, 1), (874, 1), (875, 256 << 32), (875, 1),
                ]
                # s60 and s61 have the same zero layout bit here. s0 at
                # 839 is not consumed on the selected dense layout path.
                for pos in (801, 839):
                    same = f"(code{i}.set! {pos} (code{i}[{pos}]! ^^^ 1))"
                    bad.append(f"Entry.accepts {same} dense{ix} {ix}")
            for pos, flip in edits:
                code = f"(code{i}.set! {pos} (code{i}[{pos}]! ^^^ {flip}))"
                bad.append(f"!Entry.accepts {code} dense{ix} {ix}")
            if ix == 1:
                # After the final LSE prefetch s16 is dead. Changing the
                # unused pointer update must not invalidate the data slice.
                dead = f"(code{i}.set! 752 (code{i}[752]! ^^^ {64 << 32}))"
                bad.append(f"Entry.accepts {dead} dense{ix} {ix}")
            rejected = f"negatives{i}"
            lines.append(f"def {rejected} := " + " && ".join(bad))
            events, allowed = dense.schedule(ix, slices[ix])
            lines.append(f"def events{ix} : List Event := " + str(events).lower())
            lines.append(f"def stores{ix} : List (List Nat) := " + str(allowed))
            joined = f"{entry} routes{ix} events{ix}"
            goals.append(
                f"({pair} && ({ok} && ({shape} && (Exec.accepts {mask} && "
                f"(StoreJoin.accepts {joined} stores{ix} && {rejected})))))"
            )
            claims.append(
                f"(({checked}) ∧ {ok} = true ∧ {shape} = true ∧ Exec.Full {mask} ∧ "
                f"StoreJoin.Checked {joined} ∧ {rejected} = true)"
            )
            terms.append(
                f"⟨⟨Raw.certify h{i}.1.1,Sync.certify h{i}.1.2⟩,h{i}.2.1,h{i}.2.2.1,"
                f"Exec.certify h{i}.2.2.2.1,StoreJoin.combined h{i}.2.2.2.2.1,h{i}.2.2.2.2.2⟩"
            )
        else:
            goals.append(f"({pair})")
            claims.append(f"({checked})")
            terms.append(f"⟨Raw.certify h{i}.1,Sync.certify h{i}.2⟩")
        if i:
            pattern = f"⟨{pattern},h{i}⟩"
        name = f"asyncRegs{i}"
        extra, queue_stats[key] = queue_age.certificate(rows, name, key)
        lines.extend(extra)
        goals.append(f"(QueueAge.check {name} && {name}Edits.all (QueueAge.violates {name}))")
        pattern = f"⟨{pattern},hq{i}⟩"
        claims.append(f"QueueAge.Checked {name} {name}Edits")
        terms.append(f"QueueAge.certify (Eq.mpr (Bool.and_eq_true _ _) hq{i})")
        label = f"warps{i}"
        full = full_at.get(key, ())
        if key in normalizers:
            _, mask_pc, limit = normalizers[key]
            full += (mask_pc,) + tuple(pc for pc in range(mask_pc + 2, limit)
                                      if words(rows[pc])[0] >> 8 == 0xd39540)
        extra, masks[key] = reconverge.certificate(rows, label, f"code{i}", extra_full=full)
        lines.extend(extra)
        goals.append(f"(Reconverge.accepts code{i} {label} && {label}Reject)")
        pattern = f"⟨{pattern},hm{i}⟩"
        claims.extend([f"Reconverge.FullWave code{i}", f"{label}Reject = true"])
        terms.extend([f"Reconverge.certify hm{i}.1", f"hm{i}.2"])
        mode, sources[key] = loading(rows, data[key])
        source_args = f"{mode} code{i} program{i} {label}"
        goals.append(f"(CausalSource.accepts {source_args} && CausalSource.rejects {source_args})")
        pattern = f"⟨{pattern},hsrc{i}⟩"
        claims.extend([f"CausalSource.Certified {mode} {bf} code{i} program{i}",
                       f"CausalSource.rejects {source_args} = true"])
        raw_ok = f"h{i}.1.1" if key in dense_keys else f"h{i}.1"
        terms.extend([f"CausalSource.certify hsrc{i}.1 (Raw.certify {raw_ok}) hm{i}.1",
                      f"hsrc{i}.2"])
        flow_args = f"code{i} program{i} paths{i}"
        goals.append(f"(CausalFlow.accepts {flow_args} {label} && CausalFlow.rejects {flow_args})")
        pattern = f"⟨{pattern},hflow{i}⟩"
        claims.extend([f"CausalFlow.Certified {flow_args}", f"CausalFlow.rejects {flow_args} = true"])
        terms.extend([f"CausalFlow.certify hflow{i}.1 hm{i}.1", f"hflow{i}.2"])
        chain_args = f"code{i} {bf} {label} program{i}"
        goals.append(f"(DynamicChain.accepts {chain_args} && DynamicChain.rejects {chain_args})")
        pattern = f"⟨{pattern},hdyn{i}⟩"
        claims.extend([f"DynamicChain.Certified {params}", f"DynamicChain.rejects {chain_args} = true"])
        dynamic = (f"DynamicChain.certify hdyn{i}.1 "
                   f"(CausalSource.certify hsrc{i}.1 (Raw.certify {raw_ok}) hm{i}.1) "
                   f"(CausalFlow.certify hflow{i}.1 hm{i}.1) hm{i}.1")
        terms.extend([dynamic, f"hdyn{i}.2"])
        counter = ".query" if key == dq else ".ordinary"
        acc_args = f"code{i} {label} {counter} program{i}"
        goals.append(f"(Accumulator.accepts {acc_args} && Accumulator.rejects {acc_args})")
        pattern = f"⟨{pattern},hacc{i}⟩"
        claims.extend([f"Accumulator.Certified code{i} {bf} {label} {counter} program{i} paths{i}",
                       f"Accumulator.rejects {acc_args} = true"])
        terms.extend([f"Accumulator.certify hacc{i}.1 hm{i}.1 ({dynamic})", f"hacc{i}.2"])
        if key in (fwd, dkv, dq):
            name = f"pairs128_{i}"
            decl, wide_packing[key] = payload.wide_decl(rows, key == fwd, name)
            lines.append(decl)
            goals.append(f"(WidePack.check code{i} {name} && WidePack.rejects code{i} {name})")
            pattern = f"⟨{pattern},hp{i}⟩"
            claims.extend([f"WidePack.Checked code{i} {name}",
                           f"WidePack.rejects code{i} {name} = true"])
            terms.extend([f"WidePack.certify hp{i}.1", f"hp{i}.2"])
            kind = ".out" if key == fwd else ".dq" if key == dq else ".kv"
            path_args = f"code{i} {kind}"
            goals.append(f"(CausalPath.valid {path_args} {name} && CausalPath.rejects {path_args})")
            pattern = f"⟨{pattern},hpath{i}⟩"
            claims.extend([f"CausalPath.Certified {path_args} {name}",
                           f"CausalPath.rejects {path_args} = true"])
            terms.extend([f"CausalPath.certify hpath{i}.1", f"hpath{i}.2"])
            goals.append(f"(CausalChoice.accepts {path_args} {label} && CausalChoice.rejects {path_args})")
            pattern = f"⟨{pattern},hchoice{i}⟩"
            claims.extend([f"CausalChoice.Certified {path_args} {name}",
                           f"CausalChoice.rejects {path_args} = true"])
            terms.extend([f"CausalChoice.certify hchoice{i}.1 hm{i}.1 "
                          f"(CausalPath.certify hpath{i}.1)", f"hchoice{i}.2"])
            goals.append(f"(CausalK.accepts {path_args} && CausalK.masks {kind} {label} && "
                         f"CausalK.rejects {path_args})")
            pattern = f"⟨{pattern},hkloop{i}⟩"
            choice = (f"CausalChoice.certify hchoice{i}.1 hm{i}.1 "
                      f"(CausalPath.certify hpath{i}.1)")
            loop = f"CausalK.certify hkloop{i}.1.1 ({choice})"
            claims.extend([f"CausalK.Certified {path_args} {name}", f"CausalK.GroupSafe {path_args}",
                           f"CausalK.Control {path_args}", f"CausalK.rejects {path_args} = true"])
            terms.extend([loop, f"CausalK.joint ({loop})",
                          f"CausalK.control hkloop{i}.1.2 hm{i}.1 hkloop{i}.1.1", f"hkloop{i}.2"])
            if key == fwd:
                tail = f"code{i} {name}"
                tail_proof = f"CausalTail.certify ht.1 hm{i}.1 (WidePack.certify hp{i}.1)"
                goals.append(f"(CausalTail.accepts {tail} {label} && CausalTail.reject {tail} {label})")
                pattern = f"⟨{pattern},ht⟩"
                claims.extend([f"CausalTail.Certified {tail}",
                               f"CausalTail.reject {tail} {label} = true"])
                terms.extend([tail_proof, "ht.2"])
                claims.append(f"CausalK.Forward code{i}")
                terms.append(f"CausalK.forward (CausalPath.certify hpath{i}.1) ({tail_proof})")
            else:
                grad = f"code{i} {'true' if key == dq else 'false'}"
                goals.append(f"(CausalGrad.accepts {grad} {name} {label} && CausalGrad.rejects {grad})")
                pattern = f"⟨{pattern},hg{i}⟩"
                claims.extend([f"CausalGrad.Certified {grad} {name}",
                               f"CausalGrad.rejects {grad} = true"])
                terms.extend([f"CausalGrad.certify hg{i}.1 hm{i}.1 (WidePack.certify hp{i}.1)",
                              f"hg{i}.2"])
                goals.append(f"(CausalGrid.accepts {grad} && CausalGrid.rejects {grad})")
                pattern = f"⟨{pattern},hj{i}⟩"
                claims.extend([f"CausalGrid.Certified {grad} {name}",
                               f"CausalGrid.rejects {grad} = true"])
                terms.extend([f"CausalGrid.certify hj{i}.1 (CausalGrad.certify hg{i}.1 "
                              f"hm{i}.1 (WidePack.certify hp{i}.1))", f"hj{i}.2"])
                claims.append(f"CausalK.Backward {grad}")
                terms.append(f"CausalK.backward (CausalPath.certify hpath{i}.1) "
                             f"(CausalGrid.certify hj{i}.1 (CausalGrad.certify hg{i}.1 "
                             f"hm{i}.1 (WidePack.certify hp{i}.1)))")
        if key in dense_keys or key in (fwd, dkv, dq):
            require(bf == "true", "store conversion requires BF16")
            routes = (f"routes{dense_keys.index(key)}" if key in dense_keys
                      else f"(StoreValue.allRoutes pairs128_{i})")
            view = counter
            if key in normalizers:
                start, mask_pc, limit = normalizers[key]
                view = f"(.norm {start} {mask_pc} {limit})"
            out_args = f"code{i} {label} {view} program{i} {routes}"
            goals.append(f"(StoreValue.check {out_args} && StoreValue.rejects {out_args})")
            pattern = f"⟨{pattern},hout{i}⟩"
            claims.extend([f"StoreValue.Certified code{i} {label} {view} program{i} paths{i} {routes}",
                           f"StoreValue.rejects {out_args} = true"])
            payload_proof = f"StoreValue.certify hout{i}.1 hm{i}.1 ({dynamic})"
            terms.extend([payload_proof, f"hout{i}.2"])
            cell = f"code{i} {label} {view} program{i} paths{i}"
            if key in dense_keys:
                ix = dense_keys.index(key)
                claims.append(f"StoreCell.Narrow {cell} dense{ix} {ix} events{ix}")
                cell_proof = (f"StoreCell.narrow (StoreJoin.combined h{i}.2.2.2.2.1) "
                         f"({payload_proof}) (by decide)")
            elif key == fwd:
                claims.append(f"StoreCell.Forward {cell}")
                cell_proof = (f"StoreCell.forward (CausalPath.certify hpath{i}.1) "
                         f"({tail_proof}) ({payload_proof})")
            else:
                is_q = "true" if key == dq else "false"
                claims.append(f"StoreCell.Backward {cell} {is_q}")
                cell_proof = (f"StoreCell.backward (q := {is_q}) (CausalPath.certify hpath{i}.1) "
                         f"(CausalGrid.certify hj{i}.1 (CausalGrad.certify hg{i}.1 hm{i}.1 "
                         f"(WidePack.certify hp{i}.1))) ({payload_proof}) (by simp)")
            terms.append(cell_proof)
            if key in (fwd, dq, dkv):
                gate_args = f"code{i} {label} {kind}"
                gate_term = f"(MaskGate.certify hgate{i}.1 hm{i}.1)"
                goals.append(f"(MaskGate.accepts {gate_args} && MaskGate.edits code{i} {kind})")
                pattern = f"⟨{pattern},hgate{i}⟩"
                claims.extend([f"MaskGate.Certified {gate_args}", f"MaskGate.edits code{i} {kind} = true"])
                terms.extend([gate_term, f"hgate{i}.2"])
                goals.append(f"(MaskOperands.accepts {gate_args} && MaskOperands.edits {gate_args})")
                pattern = f"⟨{pattern},hoper{i}⟩"
                trees = f"(MaskOperands.certify hoper{i}.1 hm{i}.1)"
                exact_gate = f"(MaskOperands.exactMask {trees} {gate_term})"
                claims.extend([f"MaskOperands.Certified {gate_args}", f"MaskOperands.edits {gate_args} = true",
                               f"MaskOperands.Exact code{i} {kind}"])
                terms.extend([trees, f"hoper{i}.2", exact_gate])
                path_term = f"(CausalPath.certify hpath{i}.1)"
                claims.append(f"MaskTrace.Certified {path_args} {name}")
                terms.append(f"MaskTrace.certify {exact_gate} {path_term} ({choice})")
                workgroup = f"WaveMachine.certify hkloop{i}.1.1 {path_term} ({choice}) {exact_gate}"
                claims.append(f"WaveMachine.Certified {path_args} {name}")
                terms.append(workgroup)
                goals.append(f"BarrierFault.check {path_args}")
                pattern = f"⟨{pattern},hbar{i}⟩"
                claims.append(f"BarrierFault.Deadlock {path_args}")
                terms.append(f"BarrierFault.certify ({workgroup}) hbar{i}")
                if key in (dq, dkv):
                    lane = "true" if key == dq else "false"
                    arg = f"code{i} {lane} program{i} paths{i}"
                    goals.append(f"((DeltaUse.covered {arg} && DeltaUse.binds code{i} asyncRegs{i} paths{i}) "
                                 f"&& DeltaUse.mutation {arg})")
                    pattern = f"⟨{pattern},huse{i}⟩"
                    claims.append(f"DeltaUse.Fault {arg}")
                    terms.append(f"DeltaUse.fault huse{i}.2")
                    delta_inputs[key] = (i, arg, workgroup)
                    product_args = f"code{i} {label} {counter} program{i} paths{i}"
                    goals.append(f"(Direct.accepts program{i} paths{i})")
                    pattern = f"⟨{pattern},hprod{i}⟩"
                    product = (f"Direct.certify (Accumulator.certify hacc{i}.1 hm{i}.1 "
                               f"({dynamic})) hprod{i}")
                    claims.append(f"Direct.Checked {product_args}")
                    terms.append(product)
                    if upstream and dot_root is not None:
                        claims.append(f"DirectCost.Checked {product_args}")
                        terms.append(f"DirectCost.certify ({product})")
                    gain_args = f"code{i} {label} paths{i} {lane}"
                    goals.append(f"(Gain.accepts {gain_args} && Gain.mutation {gain_args})")
                    pattern = f"⟨{pattern},hgain{i}⟩"
                    gain_fault = f"Gain.fault hgain{i}.1 hm{i}.1 hgain{i}.2"
                    claims.append(f"Gain.Fault code{i} paths{i} {lane}")
                    terms.append(gain_fault)
                    if upstream and dot_root is not None:
                        claims.append(f"GainScore.Checked code{i} paths{i} {lane}")
                        terms.append(f"GainScore.certify ({gain_fault})")
                    score_args = f"code{i} {label} {lane} program{i} paths{i}"
                    goals.append(f"(LogitPath.accepts {score_args} && LogitPath.redirect {score_args})")
                    pattern = f"⟨{pattern},hscore{i}⟩"
                    score = (f"LogitPath.certify (Accumulator.certify hacc{i}.1 hm{i}.1 "
                             f"({dynamic})) hscore{i}.1")
                    claims.extend([f"LogitPath.Checked code{i} {label} {lane} {counter} program{i} paths{i}",
                                   f"LogitPath.Fault {score_args}"])
                    terms.extend([score, f"LogitPath.fault hscore{i}.1 hscore{i}.2"])
                    if upstream and dot_root is not None:
                        claims.append(f"LogitCost.Checked code{i} {label} {lane} {counter} paths{i}")
                        terms.append(f"LogitCost.certify ({score}) (GainScore.certify ({gain_fault}))")
                if key == dq:
                    goals.append(f"(QueryMask.check code{i} && QueryMask.mutation code{i} && "
                                 f"QueryPanel.check code{i} program{i} && QueryPanel.mutation code{i} program{i})")
                    pattern = f"⟨{pattern},hqmask{i}⟩"
                    mask_ok = f"QueryMask.certify hqmask{i}.1.1.1 hqmask{i}.1.1.2"
                    panel_src = f"CausalSource.certify hsrc{i}.1 (Raw.certify {raw_ok}) hm{i}.1"
                    claims.extend([f"QueryMask.Checked code{i}", f"QueryPanel.Checked code{i} program{i}",
                                   f"QueryPanel.Fault code{i} program{i}"])
                    terms.extend([mask_ok, f"QueryPanel.certify hqmask{i}.1.2 ({panel_src})",
                                  f"QueryPanel.fault hqmask{i}.2"])
                    if upstream and dot_root is not None:
                        claims.append(f"QueryVisibility.Checked code{i}")
                        terms.append(f"QueryVisibility.certify ({mask_ok})")
                    goals.append(f"(QueryLink.check code{i} {label} paths{i} && "
                                 f"QueryLink.mutation code{i} {label} paths{i})")
                    pattern = f"⟨{pattern},hql{i}⟩"
                    claims.extend([f"QueryLink.Checked code{i} {label} {counter} paths{i}",
                                   f"QueryLink.Fault code{i} {label} paths{i}"])
                    terms.extend([f"QueryLink.certify hql{i}.1 hqmask{i}.1.1.1 ({score})",
                                  f"QueryLink.fault hql{i}.2"])
                    if upstream and dot_root is not None:
                        claims.append(f"SelectedCost.Checked code{i} {label} true {counter} paths{i}")
                        terms.append(f"SelectedCost.certify (q:=true) ⟨hql{i}.1,hqmask{i}.1.1.1⟩ "
                                     f"(LogitCost.certify ({score}) (GainScore.certify ({gain_fault})))")
                        claims.append(f"SelectedCost.Fault code{i} {label}")
                        terms.append(f"SelectedCost.fault (QueryLink.fault hql{i}.2)")
                if key == dkv:
                    kv_code, kv_work = f"code{i}", workgroup
                    goals.append(f"(KVMask.check code{i} && KVMask.mutation code{i} && "
                                 f"KVMask.checked code{i} && KVMask.changed code{i})")
                    pattern = f"⟨{pattern},hkm{i}⟩"
                    mask_ok = f"KVMask.certify hkm{i}.1.1.1"
                    mask_edit = f"KVMask.fault hkm{i}.1.1.1 hkm{i}.1.1.2"
                    mask_inputs = f"KVMask.inputsChecked ({mask_ok}) hkm{i}.1.2 hkm{i}.2"
                    claims.extend([f"KVMask.Checked code{i}", f"KVMask.Fault code{i}",
                                   f"KVMask.Certificate code{i}"])
                    terms.extend([mask_ok, mask_edit, mask_inputs])
                    if upstream and dot_root is not None:
                        claims.append(f"KVVisibility.Checked code{i}")
                        terms.append(f"KVVisibility.certify ({mask_inputs}) ({mask_edit})")
                    goals.append(f"KVLink.check code{i} {label} paths{i}")
                    pattern = f"⟨{pattern},hkl{i}⟩"
                    claims.append(f"KVLink.Checked code{i} {label} {counter} paths{i}")
                    terms.append(f"KVLink.certify hkl{i} hkm{i}.1.2 ({mask_inputs}) ({score})")
                    if upstream and dot_root is not None:
                        claims.append(f"SelectedCost.Checked code{i} {label} false {counter} paths{i}")
                        terms.append(f"SelectedCost.certify (q:=false) ⟨hkl{i},hkm{i}.1.2⟩ "
                                     f"(LogitCost.certify ({score}) (GainScore.certify ({gain_fault})))")
                    goals.append(f"KVStats.accepts code{i}")
                    pattern = f"⟨{pattern},hKVStats⟩"
                    claims.extend([f"KVStats.Checked code{i}", f"KVStats.Fault code{i}"])
                    terms.extend(["KVStats.certify hKVStats", "KVStats.fault hKVStats"])
                    kv_bias_args = f"code{i} asyncRegs{i} {label} program{i} paths{i}"
                    goals.append(f"(KBias.accepts {kv_bias_args} && KBias.mutation {kv_bias_args})")
                    pattern = f"⟨{pattern},hKBias⟩"
                    safe = f"(QueueAge.certify (Eq.mpr (Bool.and_eq_true _ _) hq{i})).1"
                    kv_bias = (f"KBias.schedule hKBias.1 hm{i}.1 {safe} huse{i}.1.2 "
                               f"(KVStats.certify hKVStats) ({workgroup}) (CausalFlow.certify hflow{i}.1 hm{i}.1)")
                    kv_variant = f"KBias.fault hKBias.2 hKBias.1 {safe} (KVStats.certify hKVStats)"
                    claims.extend([f"KBias.Schedule code{i} program{i} paths{i}", f"KBias.Fault {kv_bias_args}"])
                    terms.extend([kv_bias, kv_variant])
                    if upstream and dot_root is not None:
                        claims.append(f"KVProbability.Fault code{i} paths{i}")
                        terms.append(f"KVProbability.fault ({kv_variant})")
                if key == dq:
                    query_code, query_work = f"code{i}", workgroup
                    goals.append(f"(QueryStats.accepts code{i} && QueryStats.Scalar.accepts code{i})")
                    pattern = f"⟨{pattern},hQS⟩"
                    claims.extend([f"QueryStats.Checked code{i}", f"QueryStats.Mistake code{i}",
                                   f"QueryStats.Scalar.Formed code{i}", f"QueryStats.Scalar.Addressed code{i}"])
                    query_proof = "(QueryStats.certify hQS.1)"
                    scalar_proof = "(QueryStats.Scalar.formed hQS.2)"
                    terms.extend([query_proof, "QueryStats.mistake hQS.1", scalar_proof,
                                  f"QueryStats.Scalar.addressed {query_proof} {scalar_proof}"])
                    qbias_args = f"code{i} paths{i} {label} asyncRegs{i}"
                    qfault_args = f"code{i} program{i} paths{i} {label} asyncRegs{i}"
                    goals.append(f"(QBias.accepts QBias.standard {qbias_args} && QBias.mutation {qfault_args})")
                    pattern = f"⟨{pattern},hQBias⟩"
                    safe = f"(QueueAge.certify (Eq.mpr (Bool.and_eq_true _ _) hq{i})).1"
                    qbias = (f"QBias.certify hQBias.1 hm{i}.1 {safe} "
                             f"(QueryStats.Scalar.addressed {query_proof} {scalar_proof})")
                    variant = f"QBias.fault hQBias.2 {safe}"
                    claims.extend([f"QBias.Delivered QBias.standard code{i} paths{i}", f"QBias.Fault {qfault_args}"])
                    terms.extend([qbias, variant])
                    if upstream and dot_root is not None:
                        claims.append(f"QueryProbability.Fault code{i} program{i} paths{i}")
                        terms.append(f"QueryProbability.fault ({qbias}) ({variant})")
                    goals.append(f"MaskOperands.delta code{i} {label}")
                    pattern = f"⟨{pattern},hchange{i}⟩"
                    claims.append(f"MaskOperands.Difference code{i}")
                    diff = f"(MaskOperands.difference {exact_gate} hchange{i})"
                    terms.append(diff)
                    claims.append(f"MaskTrace.Changed code{i}")
                    terms.append(f"MaskTrace.changed {path_term} {exact_gate} {diff}")
                mask = f"code{i} {kind} {name}"
                goals.append(f"(StoreMask.check {mask} && StoreMask.erase {mask})")
                pattern = f"⟨{pattern},hspan{i}⟩"
                claims.append(f"StoreMask.erase {mask} = true")
                terms.append(f"hspan{i}.2")
                precise = f"(StoreMask.precise {exact_gate} hspan{i}.1)"
                claims.append(f"StoreMask.Precise {mask}")
                terms.append(precise)
                if key == fwd:
                    claims.append(f"StoreMask.Output {cell} {name}")
                    cell_proof = (f"StoreMask.output {exact_gate} hspan{i}.1 (CausalPath.certify hpath{i}.1) "
                                  f"({tail_proof}) ({payload_proof})")
                    terms.append(cell_proof)
                    stat = f"code{i} {label}"
                    goals.append(f"(CausalStatistic.validate {stat} && CausalStatistic.rejected {stat})")
                    pattern = f"⟨{pattern},hstat{i}⟩"
                    claims.extend([f"CausalStatistic.Contract {stat}", f"CausalStatistic.Fault {stat}",
                                   f"CausalStatistic.rejected {stat} = true"])
                    stat_proof = f"(CausalStatistic.certify hstat{i}.1 hm{i}.1 ({workgroup}))"
                    terms.extend([stat_proof,
                                  f"CausalStatistic.fault hstat{i}.2", f"hstat{i}.2"])
                    goals.append(f"NormalPath.accepts code{i}")
                    pattern = f"⟨{pattern},hnorm{i}⟩"
                    claims.append(f"NormalPath.Checked code{i}")
                    terms.append(f"NormalPath.certify hnorm{i}")
                    if upstream and dot_root is not None:
                        claims.append(f"LogStatistic.Fault code{i}")
                        terms.append(f"LogStatistic.fault hnorm{i}")
                        claims.append(f"LogStatistic.Schedule code{i}")
                        log_schedule = f"LogStatistic.scheduled {stat_proof} (NormalPath.certify hnorm{i})"
                        terms.append(log_schedule)
                    grid_fwd = f"OutputGrid.forward ({workgroup}) ({cell_proof})"
                    output_group, output_code = name, f"code{i}"
                    claims.extend([f"OutputGrid.Forward {cell} {name}", f"OutputGrid.FullO code{i} {name}"])
                    terms.extend([grid_fwd, f"OutputGrid.fullO ({grid_fwd})"])
                else:
                    arms = f"CausalGrad.certify hg{i}.1 hm{i}.1 (WidePack.certify hp{i}.1)"
                    grid = f"CausalGrid.certify hj{i}.1 ({arms})"
                    final = (f"FinalCell.certify (q := {is_q}) (CausalPath.certify hpath{i}.1) "
                             f"({loop}) ({arms}) ({grid}) ({payload_proof}) (by simp) (by simp)")
                    claims.append(f"StoreMask.Gradients {cell} {name} {is_q}")
                    grad = f"StoreMask.gradients (q := {is_q}) {precise} ({final})"
                    terms.append(grad)
                    grid_back = f"OutputGrid.gradients ({workgroup}) ({grad})"
                    claims.extend([f"OutputGrid.Gradients code{i} {label} program{i} paths{i} {name} {is_q}",
                                   f"OutputGrid.FullG code{i} {name} {is_q}"])
                    terms.extend([grid_back, f"OutputGrid.fullG ({grid_back})"])
            cells[key] = (cell, cell_proof)
    require(len(wide_packing) == 3, "missing causal BF16 packing proof")
    ids = [sorted(data).index(key) for key in dense_keys]
    claims.append("LSE.Linked " + " ".join(f"code{i} dense{ix}" for ix, i in enumerate(ids)))
    terms.append("LSE.link " + " ".join(f"(StoreJoin.combined h{i}.2.2.2.2.1)" for i in ids))
    if dot_root is not None:
        lines.extend(delta.declarations(dot_root, fixture))
        goals.append("((Delta.accepted dotCode && Delta.paired dotPairs) && dotNegatives)")
        pattern = f"⟨{pattern},hDot⟩"
        claims.extend(["Delta.Checked dotCode dotPairs", "dotNegatives = true"])
        terms.extend(["Delta.certify hDot.1", "hDot.2"])
        claims.append("DotGrid.Safe false dotCode")
        terms.append("DotGrid.safe (w := false) (c := dotCode) (Delta.certify hDot.1).1")
        cell, cell_proof = cells[dense_keys[0]]
        claims.append(f"StoreCell.ToDense {cell} dense0 dotCode")
        terms.append(f"StoreCell.dense ({cell_proof}) (Delta.certify hDot.1).1")
        for ix in (1, 2):
            i = ids[ix]
            claims.append(f"Delta.Uses dotCode code{i} dense{ix} {ix}")
            terms.append(f"Delta.uses (Delta.certify hDot.1).1 (StoreJoin.combined h{i}.2.2.2.2.1)")
        if upstream:
            claims.append("Delta.Value dotCode dotPairs")
            terms.append("Delta.value (Delta.certify hDot.1)")
            f, v, q = ids
            claims.append(f"Fold.Transfer code{f} dense0 dotCode dotPairs")
            terms.append(f"Fold.transfer (Fold.forward (StoreJoin.combined h{f}.2.2.2.2.1)) "
                         "(Delta.certify hDot.1)")
            claims.append(f"Fold.Chain code{f} dense0 dotCode dotPairs code{v} dense1 code{q} dense2")
            terms.append(f"Fold.chain (StoreJoin.combined h{f}.2.2.2.2.1) (Delta.certify hDot.1) "
                         f"(StoreJoin.combined h{v}.2.2.2.2.1) (StoreJoin.combined h{q}.2.2.2.2.1)")
    if wide_dot:
        lines.extend(delta.declarations(dot_root, fixture, wide=True))
        goals.append("((Wide.accepted wideCode && Wide.paired widePairs) && wideNegatives)")
        pattern = f"⟨{pattern},hWide⟩"
        claims.extend(["Wide.Checked wideCode widePairs", "wideNegatives = true"])
        terms.extend(["Wide.certify hWide.1", "hWide.2"])
        gradient_inputs = []
        for key, checked in [(dq, f"⟨{query_proof},QueryStats.Scalar.addressed {query_proof} {scalar_proof}⟩"),
                             (dkv, "(KVStats.certify hKVStats)")]:
            j, use_args, waves = delta_inputs[key]
            operands = (f"huse{j}.1.2 (QueueAge.certify (Eq.mpr (Bool.and_eq_true _ _) hq{j})).1 "
                        f"huse{j}.1.1 {checked} ({waves}) (CausalFlow.certify hflow{j}.1 hm{j}.1) "
                        f"(Wide.certify hWide.1)")
            gradient_inputs.append((j, key == dq, checked, use_args, operands))
            claims.extend([f"DeltaUse.Supplied {use_args} wideCode", f"DeltaUse.AllUses {use_args} wideCode"])
            terms.extend([f"DeltaUse.supply {operands}", f"DeltaUse.allUses {operands}"])
        claims.append(f"KVStats.Linked {output_code} {kv_code} wideCode")
        terms.append(f"KVStats.link (KVStats.certify hKVStats) {stat_proof} ({kv_work}) (Wide.certify hWide.1)")
        claims.append(f"QueryStats.Linked {output_code} {query_code} wideCode")
        terms.append(f"QueryStats.link {query_proof} {stat_proof} ({query_work}) (Wide.certify hWide.1)")
        claims.append(f"CausalTail.Handoff {tail} wideCode")
        terms.append(f"CausalTail.handoff ({tail_proof}) (Wide.certify hWide.1).1")
        claims.append("DotGrid.Safe true wideCode")
        terms.append("DotGrid.safe (w := true) (c := wideCode) (Wide.certify hWide.1).1")
        cell, cell_proof = cells[fwd]
        grid_link = f"OutputGrid.handoff ({grid_fwd}) (Wide.certify hWide.1).1"
        claims.append(f"OutputGrid.Handoff {cell} {output_group} wideCode")
        terms.append(grid_link)
        claims.append(f"StoreMask.ToWide {cell} wideCode")
        terms.append(f"StoreMask.wide ({cell_proof}) (Wide.certify hWide.1).1")
        if upstream:
            claims.append("Wide.Value wideCode widePairs")
            terms.append("Wide.value (Wide.certify hWide.1)")
    dot_waits = {}
    if dot_root is not None:
        from . import dot_wait
        programs = [(delta.KEY, "dot")]
        if wide_dot:
            programs.append((delta.WIDE, "wide"))
        for key, prefix in programs:
            name = prefix + "Waits"
            defs, dot_waits[key] = dot_wait.certificate(dot_root, key, name)
            lines.extend(defs)
            goals.append(f"(DotWait.check {name} && {name}Reject)")
            pattern = f"⟨{pattern},h{name}⟩"
            claims.extend([f"DotWait.Safe {name}", f"{name}Reject = true"])
            terms.extend([f"DotWait.safe h{name}.1", f"h{name}.2"])
            if upstream:
                lines.extend(dot_wait.trees(dot_root, key, prefix))
                goals.append(f"(DotTree.matchesPairs {prefix}Pairs {prefix}Trees {prefix}Roots)")
                pattern = f"⟨{pattern},h{prefix}Tree⟩"
                claims.append(f"DotTree.Fit {prefix}Pairs {prefix}Trees")
                terms.append(f"DotTree.fit h{prefix}Tree")
                if prefix == "wide":
                    claims.append("DotTree.WideFit wideCode wideTrees")
                    fit = "DotTree.wideFit (Wide.certify hWide.1) (DotTree.fit hwideTree)"
                    terms.append(fit)
                    claims.append(f"ScheduledDot.Schedule {output_code} {output_group} wideCode wideTrees")
                    terms.append(f"ScheduledDot.schedule ({grid_link}) (Wide.certify hWide.1) hwideTree")
                    for j, query, checked, use_args, operands in gradient_inputs:
                        goals.append(f"(ScheduledGradient.redirect code{j} {str(query).lower()} paths{j})")
                        pattern = f"⟨{pattern},hredirect{j}⟩"
                        claims.append(f"ScheduledGradient.Fault {use_args} wideCode wideTrees")
                        terms.append(f"ScheduledGradient.fault (DeltaUse.fault huse{j}.2) hredirect{j} "
                                     f"{checked} (DeltaUse.allUses {operands}) (Wide.certify hWide.1) hwideTree")
                        claims.append(f"ScheduledGradient.Schedule {output_code} {output_group} "
                                      f"{use_args} wideCode wideTrees")
                        grad_schedule = (f"ScheduledGradient.schedule (ScheduledDot.schedule ({grid_link}) "
                                         f"(Wide.certify hWide.1) hwideTree) (DeltaUse.allUses {operands})")
                        terms.append(grad_schedule)
                        if query:
                            claims.append(f"QueryProbability.Schedule {output_code} {output_group} "
                                          f"code{j} program{j} paths{j} wideCode wideTrees")
                            terms.append(f"QueryProbability.schedule ({log_schedule}) ({grad_schedule}) ({qbias})")
                        else:
                            claims.append(f"KVProbability.Schedule {output_code} {output_group} "
                                          f"code{j} program{j} paths{j} wideCode wideTrees")
                            terms.append(f"KVProbability.schedule ({log_schedule}) (ScheduledDot.schedule "
                                         f"({grid_link}) (Wide.certify hWide.1) hwideTree) "
                                         f"(Wide.certify hWide.1).1 ({kv_bias})")
                    claims.append("ScheduledDot.Fault wideCode wideTrees")
                    terms.append("ScheduledDot.fault (Wide.certify hWide.1) hwideTree")
                    claims.append(f"Wide.Transfer {tail} wideCode wideTrees")
                    terms.append(f"Wide.transfer (CausalTail.handoff ({tail_proof}) "
                                 f"(Wide.certify hWide.1).1) ({fit})")
    if upstream:
        for ix, name in enumerate(("Forward", "KeyValue", "Query")):
            i = sorted(data).index(dense_keys[ix])
            claims.append(f"Fold.{name} code{i} dense{ix}")
            lemma = name[0].lower() + name[1:]
            terms.append(f"Fold.{lemma} (StoreJoin.combined h{i}.2.2.2.2.1)")
    combined = " ∧\n    ".join(claims)
    lines += [
        "def accepted := " + " &&\n    ".join(goals),
        "theorem sound (yes : accepted = true) : " + combined + " := by",
        "  simp only [accepted, Bool.and_eq_true] at yes",
        f"  obtain {pattern} := yes",
        "  exact ⟨" + ",".join(terms) + "⟩",
        "#print axioms sound",
        "theorem result : " + combined + " := sound (by native_decide)",
        "#print axioms result",
    ]
    src = "\n".join(lines) + "\n"
    cwd = machine.ROOT
    env = os.environ.copy()
    if upstream:
        # Print only the two combined declarations here. The universal
        # theorems are also audited separately in tools/integrate.py.
        bridge = chain_source() if dot_root is not None else fold_source()
        bridge = re.sub(r"^#print axioms .*?$", "", bridge, flags=re.M)
        src = src.replace("open Hcu.Attention.Dense", bridge + "\nopen Hcu.Attention.Dense", 1)
        cwd = machine.ROOT.parent / "specs"
        env["LEAN_PATH"] = str(machine.ROOT / ".lake/build/lib/lean")
    proc = subprocess.run(
        machine.backend(),
        cwd=cwd,
        env=env,
        input=src,
        capture_output=True,
        encoding="utf8",
        timeout=600,
    )
    require(
        proc.returncode == 0,
        "private ISA check failed: " + (proc.stdout + proc.stderr)[:420],
    )
    clean, closed = machine.dependencies(proc.stdout)
    return dict(
        source=sha256(src.encode()).hexdigest(),
        soundness_axioms=clean,
        closed_instance_axioms=closed,
        synchrony=conditions,
        wide_packing=wide_packing,
        causal_forward=dict(
            kernel=fwd, rows=129, heads=2, width=128, dependencies=29,
            output_halfwords=33024, last_threads=[0, 16, 32, 48],
            erased=27, clobbers=3, dropped_exec_demand=1, dot_handoff=wide_dot,
            requires=("entry ABI and CausalTail.Live, reaching the normal output arm, "
                      "projected ISA and Pack.Sem, committed O visible at dot load; "
                      "no claim for the input arithmetic or the zero arm"),
        ),
        causal_paths=dict(
            branches=dict(output=9, query=7, key_value=7), store_groups=9, gate_cases=18,
            feasible_block_wave_pairs=24, branch_edits=23, bypass_reentry_fill_edits=27,
            scalar_and_mask_edits=134, window_edits=3,
            requires=("terminating wave trace, slice inputs (129, window 0, restored spills "
                      "and block indices), projected registers and SCC preserved between sites, "
                      "EXEC consistent with row masks; no hardware progress conclusion"),
        ),
        matrix_sources=sources,
        dynamic_chains=dict(
            histories=sum(s["chains"] for s in sources.values()),
            broken_links=sum(s["steps"] - s["chains"] for s in sources.values()),
            requires=("one wave history for all lanes and output components; projected ALU frame, "
                      "retired memory, wave64 MMAC semantics with the supplied instruction operator. "
                      "Conditional on reaching the terminal PC. No tensor address or FP guarantee."),
        ),
        accumulators=dict(
            functions=len(data),
            components=4 * sum(len(p["chains"]) for p in data.values()),
            direct_zero=sum(not tr for p in data.values() for tr, _ in p["chains"]),
            transposed=sum(bool(tr) for p in data.values() for tr, _ in p["chains"]),
            counter_kernel=dq,
            requires=("Chain tail reached. D128 causal dQ uses CausalK.Trace, others use Arrive. "
                      "Local move, packed multiply, frame and wave64 arithmetic semantics. "
                      "Reconstructs the seed from zero, prior chain visits and scale operands. "
                      "Scale factors and tile correspondence to tensors remain separate."),
        ),
        store_cells=dict(
            functions=len(cells), dense_coordinates=4*128*2*64, causal_coordinates=4*129*2*128,
            causal_mask_paths=16+64+64, causal_exec_edits=1+4+4,
            compare_to_exec=dict(arms=9, unique_sites=7, direct=4, spilled=3,
                                 halves_per_site=2, overlapping_edits=7, neighboring_controls=7,
                                 fixed_graph=True, cmp_inputs="derived from entry IDs and shape cuts"),
            mask_operands=dict(arms=9, unique_sites=7, clobbers=7, neighboring_controls=7,
                               inactive_lanes=True, dq_erased_immediates=[542, 2445],
                               dq_changed_threads=[[], [], [], [0, 16, 32, 48]],
                               dq_changed_row=192, dq_branch=dict(pc=3616, original=3722, edited=3617)),
            workgroups=dict(waves=4, launches=dict(out=3, dq=1, kv=2), max_steps=127996,
                            scheduling="arbitrary non-stuttering local steps and joint barrier release",
                            progress_from_all_prefixes=True,
                            barrier_faults=dict(out=1640, dq=3511, kv=3694, block=0, waiting_wave=0,
                                                bypass_waves=[1, 2, 3], offline_only=True,
                                                status="deadlock_in_four_wave_model",
                                                other_waves_halted=True,
                                                completion_if_last_wave_can_release_alone=True)),
            delta_consumers=dict(query_slots=64, kv_slots=32, checked_vm_history=True,
                                 every_transposed_half=bool(wide_dot), numerical_bridge=bool(wide_dot and upstream),
                                 wrong_row_mutations=[1212, 1581],
                                 local_bf16_after_redirect=[0, 128] if wide_dot and upstream else None),
            selected_score=dict(uses=dict(dq=64, dk=32, dv=32), predicate_swap=972,
                                wrong_visible=[0, 64], wrong_hidden=[0, 0],
                                nv_bound=bool(upstream and dot_root is not None),
                                scope="local branch and predicate semantics, decoded live inputs, slot coordinates"),
            query_mask=dict(branches=[928, 2818], vector_steps=105, slots=64, trips=[2, 3],
                            diagonal_edit=970, nv_visible=bool(upstream and dot_root is not None),
                            scope="length 129, live input slices and nonempty EXEC"),
            query_panel=dict(issues=8, slots=64, consumers=["QK", "dP"], lds_edit=896,
                             scope="direct B register lineage to retired LDS reads, relative packet coordinates"),
            kv_mask=dict(branches=[1185, 3087], vector_steps=63, distances=192,
                         diagonal_edit=1196, lane_edit=794, nv_visible=bool(upstream and dot_root is not None),
                         scope="projected index definitions, length 129 and live slice operands"),
            logit_path=dict(dq_starts=[912, 2802], kv_starts=[1179, 3081],
                            move_edits=[942, 1266], dq_join=1034, bypass=928,
                            conditional_mask=True, nv_error_terms=bool(upstream and dot_root is not None)),
            direct_gradient=dict(issues=8, products=128, register_stream=True,
                                 nv_error_terms=bool(upstream and dot_root is not None)),
            backward_gain=dict(offset=0xdc, edited_offset=0xd8, dq=[21, 35, 1034, 2924],
                               kv=[24, 29, 1252, 3153], same_graph=True,
                               nv_score_bound=bool(upstream and dot_root is not None)),
            kv_statistics=dict(priming_loads=[802, 2710], last_query=128,
                               dot_packets=[1257, 3159], reverse_prefetch=[1387, 3289],
                               skip_on_last=[1379, 3281], trips=[[3, 1], [2, 2]],
                               same_graph_cross_head=1387, scheduled_writers=bool(wide_dot),
                               same_turn_statistics=True, paired_users=32, adjacent_row_edit=[1300, 1331],
                               second_visit=1346, adjacent_separation=bool(upstream and dot_root is not None),
                               scheduled_probability=bool(upstream and wide_dot)),
            query_statistics=dict(lse_pc=[638, 651, 2529, 2542], dot_pc=[664, 665, 2555, 2556],
                                  heads=2, lse_rows=129, dot_rows=256, readers_per_row=4,
                                  scalar_replay=True, scheduled_writers=bool(wide_dot),
                                  wrong_row_if_pc651_offset_zero=64, bias_inputs=64,
                                  checked_waits_and_vcc=True, changed_sign_pc=706, changed_fma=1035,
                                  sign_separation=bool(upstream and dot_root is not None),
                                  scheduled_probability=bool(upstream and wide_dot)),
            causal_lse=dict(store_pc=1635, scalar_branches=[1574, 1577, 1583, 1589, 1592, 1598],
                            gate_pc=1616, cndmask_sources=[1496, 1536], fp32_coordinates=258,
                            unique_writers=True, bytes=1032, shared_forward_history=True,
                            normalization=dict(null_abi_offset=0x230, scale_offset=0xd8, source_if_null=1536,
                                               exchange_xor=[32, 16], operands_checked=True,
                                               numerical_bridge=bool(upstream and dot_root is not None),
                                               target="FA2 forward softmax_lse 1x2x129 D128",
                                               conditions="PC 5 pair zero, all relevant lanes active, "
                                                          "finite non-FTZ RNE, log2 error delta; residual "
                                                          "before reduction and max shift error remain",
                                               offline_edit=dict(pc=579, changed=32, first_sum=5, edited_sum=4,
                                                                 same_graph=True, input="lane l+16 = 2, others 1",
                                                                 log_separation="max 0, same partials, total log costs < 1/5"
                                                                 if upstream and dot_root is not None else None)),
                            erased_sites=26, carry_edits=1, offline_mask_edit=dict(
                                pc=1611, original=48, changed=32, wave_choices_unchanged=True,
                                same_address_threads="t and t+16", affected_rows_per_head=129),
                            requires="zero layout, projected file semantics, ABI shape and nonaliasing, "
                                     "consistent SCC/EXEC for v72 origin. No unconditional LSE tolerance."),
            shared_images=dict(outputs=["O", "dQ", "dK", "dV"], bytes_per_image=66048,
                               halfwords_per_image=33024, schedules=["O", "dQ", "dK+dV"],
                               last_issue=True, dot_reads_same_O=wide_dot,
                               upstream_row_error=("FA2 signed propagation + per-node RNE FP32 budget "
                                                   "or exponent 255 witness" if wide_dot and upstream else None)),
            causal_gradient_last_issues=3*129*2*128, causal_double_issues=2*64*2*128,
            dense_dot_reads=128*2*64 if dot_root is not None else 0,
            causal_dot_reads=129*2*128 if wide_dot else 0,
            requires=("Dense raw Entry choices, causal completed counter traces, SCC/EXEC "
                      "for normalization, dense enabled lane, causal launch IDs, length and tile count "
                      "and local ISA semantics. Last issued "
                      "causal gradient store follows from the completed history. Device "
                      "visibility still requires per-thread order. Dot handoff assumes the two stored halves "
                      "are visible. Row error uses exact dO, no FP32 overflow or FTZ. "
                      "No conclusion on numerical accuracy of the softmax recurrence."),
        ),
        stored_accumulators=dict(
            dense_pairs=sum(map(len, pairs.values())),
            causal_pairs=sum(p["pairs"] for p in wide_packing.values()),
            normalizers=normalizers, erased_gate_words=8, removed_exec_labels=2,
            removed_path_rules=3,
            requires=("Six BF16 main kernels. Reached and enabled stores, local arithmetic, "
                      "register frame, SDWA/pack and active mask semantics. "
                      "Forward SCC/EXEC transfer and D128 dQ counter path. "
                      "This derives the expression read by the store. It does not prove "
                      "scale values, input tensor correspondence or memory visibility."),
        ),
        nonlinear_delivery=dict(
            functions=len(data), probability=304, gradient=288, source_edges=2336,
            packed_word_uses=1792, half_uses=3584, erased_exp_or_pack=1184,
            reversed_sub=288, reversed_and_retagged=288, erased_delta=288, wrong_multiplier=288,
            requires=("per-lane ISA frame and single instruction semantics with retired loads, "
                      "per-kernel conversion and projected control flow. Gain, bias, score, "
                      "dP value, correction address and numerical errors are not discharged."),
        ),
        causal_sources=dict(
            chains=180, static_matrix_pcs=928, step_references=960, shared_prefix_references=32,
            demands=dict(output=1260, query=3872, key_value=1936),
            source_edits=720, unrelated_writes=181, mask_edits=16,
            requires=("projected VGPR and EXEC effects, row comparison live-ins and load packet "
                      "semantics; excludes memory contents, initial seed values, inter-iteration "
                      "arithmetic and numerical correctness"),
        ),
        causal_loops=dict(
            # Per wave, in increasing block-index order.
            trips=dict(output=[3, 2, 1], query=[[2, 3]], key_value=[[3, 1], [2, 2]]),
            mmac=dict(output=[192, 128, 64], query=[960], key_value=[512, 512]),
            barriers=dict(output=[40, 27, 14], query=[118], key_value=[128, 128]),
            prefix_bound_exclusive=32000, full_exec_sites=5, branch_tests=13,
            erased_control_words=45, prefix_or_trace_edits=18,
            requires=("CausalChoice slice premises and integer counter projection, including "
                      "saved predicates; group progress treats non-barrier PCs as local steps. "
                      "No memory completion, visibility or per-instruction FP conclusion."),
        ),
        causal_backward=dict(
            query=dq, key_value=dkv, address_groups=8, dependencies=dict(query=51, key_value=32),
            erased=32, operand_edits=18, spill_clobbers=2, unrelated_spill_controls=2,
            row_starts=dict(query=[[0], [128]], key_value=[[0, 64], [128, 64]]),
            schedule_dependencies=20, schedule_edits=36, kv_same_thread_revisit_rows=[64, 127],
            requires=("CausalGrad.Inputs for address slices, length 129 at shape reads, launch IDs, "
                      "normal visits, compiler spill slots, projected ISA, Pack.Sem and visibility "
                      "in thread order for overlapping stores; excludes zero-fill and liveness"),
        ),
        wide_packing_requires=(
            "BF16 paths in the 129-row case, straight-line active lanes, "
            "Pack.Sem for SDWA and conversion; excludes FP32 statistics, "
            "zero-fill paths, incoming address values and upstream arithmetic"
        ),
        full_wave=masks,
        full_wave_requires=(
            "full initial EXEC, projected mask actions and scalar clobbers, DTK words; "
            "all paths reaching MMAC/barrier, independent of barrier liveness"
        ),
        register_waits=queue_stats,
        register_wait_assumptions=(
            "DTK explicit register and CFG projection; younger same-class issues count, "
            "FIFO within each global, DS and scalar class; no LDS alias or cache claim"
        ),
        dense_liveness=list(dense_keys),
        causal_dot=(dict(code=delta.WIDE, instances=1024, instructions=832,
                         negative_edits=len(delta.WIDE_EDITS), equivalent_edits=1,
                         ideal_value=upstream,
                         requires="DTK text, ABI 129 rows, strides 256/128, padded Delta pitch 256, "
                                  "null prefix array, unit scale, projected product pairing and "
                                  "butterflies, zero propagation and ideal real arithmetic")
                    if wide_dot else None),
        dense_dot=(dict(code=delta.KEY, instances=512, instructions=480,
                        negative_edits=len(delta.EDITS), equivalent_edits=1,
                        ideal_value=upstream,
                        requires="DTK text, uniform branches, ABI strides 128/64, null prefix "
                                 "array, unit scale, shared dO/O/Delta and launch ordering, "
                                 "projected product pairing and exchange, ideal real arithmetic")
                   if dot_root is not None else None),
        packed_stores=sum(map(len, pairs.values())),
        address_stores=sum(len(routes) for routes in pairs.values()),
        address_negative_checks=9,
        accumulator_negative_checks=9,
        row_max_negative_checks=4,
        denominator_negative_checks=5,
        operand_negative_checks=22,
        pipeline_negative_checks=18,
        panel_negative_checks=12,
        statistic_negative_checks=10,
        buffer_negative_checks=15,
        lse_negative_checks=30,
        lse_compatible_changes=2,
        unused_pointer_controls=1,
        dense_statistic_loads=[0, 16, 4],
        dense_direct_panels=[2, 8, 8],
        dense_buffer_per_active_wave=[12, 24, 16],
        accumulator_halves=2 * sum(map(len, pairs.values())),
        dense_fa2_bounds=upstream,
        dot_waits=dot_waits,
        dot_grid_safety=(dict(byte_frame=True, conflict_free=True, projected_progress=True,
                              local_expression_bounds=upstream,
                              requires="DTK register and branch projection, no input-output aliasing, "
                                       "finite wait and wave exchange progress, zero-count retirement")
                         if dot_root is not None else None),
        dense_delta_to_ds=upstream and dot_root is not None,
        dense_fa2_conditions=(
            "finite real observation of each dynamic MMAC, rescale and store; "
            "predicted bounds require per-slot operand, MMAC, shift and cast limits; "
            "single split, nonzero gradient scale, no dQ cap; "
            + ("four-kernel ideal chain requires nonempty rows; Delta-to-dS transfer requires dense "
               "forward slot budgets, local lane and butterfly errors, P/dP and dS formation errors"
               if dot_root is not None else "reference LSE and Delta are inputs")
            if upstream else None
        ),
        dense_entry_cuts=[779, 1071, 822],
        dense_mmac_per_active_wave=[64, 256, 192],
        scope="private row boundaries, branch targets, all MMAC sites and projected LDS waits, FMA, EXP2, SUB, MUL and packing words, dense scalar registers, liveness masks, EXEC restoration, entry-to-epilogue symbolic scalar and vector addresses with carry, tile index operations and affine direct A-panel, BUFFER descriptors and per-lane vector offsets, LSE and Delta addresses including ADDC and signed prefetch offsets and operand provenance from the selected global and LDS reads through QK, dP, P, dS and BF16 packing, both 64-wide MMAC passes from zero with forward max support, exchange waits, exp2 rescaling, multiplicity-checked row sums, optional sink arithmetic and guarded normalization or backward scaling, BF16 conversion and store operands",
        requires="finite paths sharing selected branch decisions for barrier agreement, DTK row split, projected CFG dataflow, dense kernarg fields and initial work-item IDs, ISA transfer rules, global contents, class FIFO completion bounds, barrier visibility and LDS layout, zero dense layout flags, shared LSE pointer with no intervening writes; native evaluation trusts compiler and runtime",
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path, help="private directory with main-*.asm")
    cli.add_argument("--wide-dot", action="store_true", help="require the D128 causal dot under --dot-root")
    cli.add_argument("--dot-root", type=Path, help="also bind dense private dot-*.asm and Delta consumers")
    cli.add_argument("--upstream", action="store_true", help="bind FA2 value bounds after tools/integrate.py")
    args = cli.parse_args()
    fixture = json.loads(DATA.with_name("attention.json").read_bytes())
    private = with_words(args.root, fixture, upstream=args.upstream, dot_root=args.dot_root, wide_dot=args.wide_dot)
    print(
        "critical guards",
        sum(len(r["guards"]) for r in private.pop("synchrony").values()),
    )
    print(private)
    print(certificate(fixture)[1])
