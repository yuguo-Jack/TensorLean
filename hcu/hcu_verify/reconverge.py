"""Infer EXEC obligations by propagating demands backwards over the DTK CFG.

This is only a certificate producer. Lean rebuilds control flow from the
words and checks every transfer, including edges back into an earlier PC.
"""

from itertools import groupby
import re

from . import main_isa as m
from .capture import require


def classify(text):
    op = text.split()[0]
    regs = re.findall(r"s\[(\d+):", text)
    idx = int(regs[0]) if regs else -1
    if op == "s_and_saveexec_b64":
        return "hold", idx
    if op == "s_or_saveexec_b64":
        return "merge", idx
    if text.startswith("s_or_b64 exec,"):
        return "restore", idx
    if text.startswith("s_xor_b64 exec,"):
        return "switch", idx
    if text.startswith("s_xor_b64") and "exec" in text:
        return "flip", idx
    if text.startswith("s_mov_b64 exec,"):
        return "narrow", idx
    if text.startswith("s_mov_b64") and text.endswith(", exec"):
        return "copy", idx
    return None, -1


def tag(lines, edges, extra_full=()):
    # -1 means EXEC is full, 2*r means the saved pair is full, and
    # 2*r+1 means the union of EXEC and the pair is full.
    labels = [set() for _ in lines]
    stack = [
        (i, -1)
        for i, line in enumerate(lines)
        if i in extra_full or line.strip().startswith(("v_mmac", "s_barrier"))
    ]
    while stack:
        j, need = stack.pop()
        if need in labels[j]:
            continue
        require(not labels[j], f"incompatible EXEC demands at {j}")
        labels[j].add(need)
        for p in edges[j]:
            text = lines[p].split("//")[0].strip()
            op, r = classify(text)
            require(
                op in {None, "narrow"} or (0 <= r < 104 and r % 2 == 0),
                f"unsupported EXEC pair at {p}",
            )
            if op == "restore" and need == -1:
                prev = 2 * r + 1
            elif op == "narrow" and need > 0 and need % 2:
                prev = need - 1
            elif op == "merge" and need == -1:
                prev = 2 * r + 1
            elif op == "switch" and need == 2 * r + 1:
                prev = -1
            elif op == "flip" and need == 2 * r + 1:
                prev = 2 * r
            elif op in {"hold", "copy"} and need in {2 * r, 2 * r + 1}:
                prev = -1
            elif op is None or (op in {"copy", "flip"} and need == -1):
                prev = need
            else:
                require(False, f"unsupported EXEC transfer at {p}")
            stack.append((p, prev))
    require(labels and labels[0] == {-1}, "missing full EXEC at entry")
    return labels


def certificate(lines, name, code, extra_full=()):
    parents = m.edges(lines)
    require(all(0 <= pc < len(lines) for pc in extra_full), "invalid EXEC demand")
    labels = tag(lines, parents, extra_full)
    tags = [next(iter(v)) + 2 if v else 0 for v in labels]
    runs = [(len(list(group)), value) for value, group in groupby(tags)]
    # At each change of obligation, a NOP would have to preserve
    # two distinct facts. Check rejection against the original labels.
    edits = sorted(
        {
            p
            for j, ps in enumerate(parents)
            for p in ps
            if tags[j] and tags[j] != tags[p]
        }
    )
    source = [
        f"def {name} := Reconverge.expand {runs}",
        f"def {name}Reject := ({edits} : List Nat).all fun pc => "
        f"!Reconverge.accepts ({code}.set! pc 0xbf800000) {name}",
    ]
    return source, dict(
        mmac=sum(line.strip().startswith("v_mmac") for line in lines),
        barriers=sum(line.strip().startswith("s_barrier") for line in lines),
        full=tags.count(1),
        saved=sum(v >= 2 and v % 2 == 0 for v in tags),
        cover=sum(v >= 2 and v % 2 == 1 for v in tags),
        edits=len(edits),
    )
