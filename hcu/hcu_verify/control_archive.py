"""Control-only archive. An event PC is the original instruction ordinal.
Every omitted instruction is fall-through in this projection. Never
interpret the archive as a substitute for the original load/store behavior.
"""

import json
from hashlib import sha256
from pathlib import Path

from .capture import require
from .synchrony import classify
from .pipeline import check_lean

DATA = Path(__file__).resolve().parents[1] / "tests/attention_sync.json"
DIGEST = "97cf16a5abcd803f8507b768a07f810b36af96aae2f97909eb7a799c055aadfa"
TAGS = (
    "s_endpgm",
    "s_barrier",
    "s_branch",
    "s_cbranch_scc0",
    "s_cbranch_scc1",
    "s_cbranch_vccz",
    "s_cbranch_vccnz",
    "s_cbranch_execz",
    "s_cbranch_execnz",
)


def extract(code):
    by = {int(line.split("//")[1].split(":")[0], 16): i for i, line in enumerate(code)}
    rows = []
    for pc, i in by.items():
        op = code[i].split()[0]
        if op not in TAGS:
            continue
        jump = 0
        if "branch" in op:
            imm = int(code[i].split("//")[1].split(":")[1].split()[0], 16) & 65535
            jump = by[pc + 4 + 4 * (imm if imm < 32768 else imm - 65536)]
        rows.append([i, TAGS.index(op), jump])
    return rows


def archive():
    raw = DATA.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "changed sync projection")
    return json.loads(raw)


def compress(rows, n):
    from bisect import bisect_left

    ids = [r[0] for r in rows]
    require(
        ids == sorted(set(ids)) and ids[-1] == n - 1 and rows[-1][1] in (0, 2),
        "invalid control projection",
    )
    ops = []
    succ = []
    nodes = []
    for j, (pc, tag, dest) in enumerate(rows):
        require(
            all(type(v) is int and 0 <= v < n for v in (pc, tag, dest))
            and tag < len(TAGS),
            "bad control event",
        )
        ops.append(TAGS[tag])
        k = bisect_left(ids, dest)
        require(k < len(ids), "out-of-range branch")
        if tag == 0:
            nodes.append(".halt")
            succ.append([])
        elif tag == 1:
            nodes.append(f".barrier {j + 1}")
            succ.append([j + 1])
        else:
            a = k if tag == 2 else j + 1
            nodes.append(f".edge {a} {k}")
            succ.append([a, k] if tag > 2 else [k])
    labels = classify(ops, succ)
    guards = [
        [ids[i], ops[i]]
        for i, (k, _) in enumerate(labels)
        if k == i + 1 and len(succ[i]) == 2
    ]
    return nodes, labels, guards


def certificate(data):
    rows = archive()
    funcs = data["functions"]
    require(
        rows.keys() == funcs.keys() - data["dots"].keys(), "wrong control inventory"
    )
    lines = [
        "import Hcu.Check.Synchrony",
        "open Hcu.Attention.Sync",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 16000000",
    ]
    claims = []
    terms = []
    decisions = {}
    for i, (key, items) in enumerate(sorted(rows.items())):
        nodes, labels, guards = compress(items, funcs[key]["instructions"])
        decisions[key] = guards
        lines.append("-- " + key)
        lines.append(f"def g{i} : Graph := #[" + ",".join(nodes) + "]")
        lines.append(f"def l{i} : Labels := #{labels}")
        lines.append(f"theorem valid{i} : Valid g{i} l{i} := valid (by decide +kernel)")
        claims.append(f"Agreement g{i} l{i}")
        terms.append(f"agreement valid{i}")
    lines.append(
        "theorem result : " + " ∧ ".join(claims) + " := ⟨" + ",".join(terms) + "⟩"
    )
    lines.append("#print axioms result")
    src = "\n".join(lines) + "\n"
    return src.encode(), dict(
        guards=decisions,
        required=sum(map(len, decisions.values())),
        fixture=DIGEST,
        proof=sha256(src.encode()).hexdigest(),
        axioms=check_lean(src),
        requires="trusted control-only projection, finite paths with equal selected branch outcomes",
    )
