"""Check explicit SGPR/VGPR dependencies in pinned row-dot disassemblies.

Initial register operands come from DTK. Branches are forward-only and
both arms are taken into account even if one is infeasible at launch.
A token stays pending until its class is drained, regardless of how
many younger requests have been issued. No FIFO assumption is needed.
"""
import re

from hcu_verify import dot
from hcu_verify.capture import require

REG = re.compile(r"\b([sv])(?:(\d+)|\[(\d+):(\d+)\])")


def regs(line):
    out = []
    for m in REG.finditer(line):
        bank = 256 if m[1] == "v" else 0
        first, last = int(m[2] or m[3]), int(m[2] or m[4])
        require(first <= last < 256, "invalid register tuple")
        out.extend(range(bank + first, bank + last + 1))
    return out


def annotate(lines, addresses):
    lut = {a: i for i, a in enumerate(addresses)}
    require(len(lines) == len(addresses) == len(lut), "bad dot PC map")
    incoming = [set() for _ in lines]
    result = []
    for pc, line in enumerate(lines):
        op = line.split()[0]
        first = line.split(",", 1)[0]
        touched = regs(line)
        vm = op == "global_load_dwordx4"
        lgkm = op.startswith("s_load_dword") or op == "ds_bpermute_b32"
        new = regs(first) if vm or lgkm else []
        require(bool(new) == (vm or lgkm), "missing async destination")
        issue = [r*4 + (1 if vm else 2) for r in new]
        wait = {"s_waitcnt vmcnt(0)": 1, "s_waitcnt lgkmcnt(0)": 2}.get(line, 0)
        require(wait or op != "s_waitcnt", "unsupported dot wait")
        preds = incoming[pc]
        out = {x for x in preds if x % 4 != wait} | set(issue)
        after = [] if op == "s_endpgm" else [pc+1]
        if op.startswith("s_cbranch_"):
            after.append(lut[addresses[pc] + 4*(1 + int(line.split()[1]))])
        elif op.startswith(("s_branch", "s_setpc", "s_swappc", "s_barrier")):
            raise ValueError("unsupported dot control transfer")
        for j in after:
            require(pc < j < len(lines), "dot control edge")
            incoming[j] |= out
        result.append((touched, issue, wait, after, sorted(preds)))
    return result


def hazards(rows):
    return [(pc, r) for pc, (refs, _, _, _, preds) in enumerate(rows)
            for r in preds if r//4 in refs]


def extract(root, key):
    asm = (root / f"dot-{key}.asm").read_text()
    lines = dot.decode(asm, key)
    addresses = [int(line.split("//")[1].split(":")[0], 16)
                 for line in asm.splitlines() if "//" in line]
    return lines, addresses, annotate(lines, addresses)


def declaration(name, rows):
    body = ", ".join("⟨" + ",".join(map(str, row)) + "⟩" for row in rows)
    return f"def {name} : DotWait.Code := #[{body}]"


def certificate(root, key, name):
    text, addresses, rows = extract(root, key)
    require(not hazards(rows), "pending register reference")
    # Change each zero wait individually and recompute annotations.
    # Some drains are redundant for this specific property.
    negatives, redundant = [], []
    for pc, (_, _, wait, _, _) in enumerate(rows):
        if not wait:
            continue
        bad = text[:pc] + ["s_nop 0"] + text[pc+1:]
        (negatives if hazards(annotate(bad, addresses)) else redundant).append(pc)
    require(negatives, "no necessary wait found")
    # The original annotation must fail the local preservation check
    # after removing a necessary wait. No real program is modified.
    edits = [f"!DotWait.check ({name}.set! {i} {{ {name}[{i}]! with drain := 0 }})"
             for i in negatives]
    defs = [declaration(name, rows), f"def {name}Reject := " + " && ".join(edits)]
    stats = dict(instructions=len(rows), registers=sum(len(r[1]) for r in rows),
                 branches=sum(len(r[3]) == 2 for r in rows),
                 necessary=negatives, redundant_for_explicit_registers=redundant)
    return defs, stats

def trees(root, key, name):
    from .dot_local import local_products

    def expr(node):
        op, pc, *args = node
        body = " ".join(str(t) if isinstance(t, int) else expr(t) for t in args)
        return f"(.{op} {pc} {body})"

    text, _, _ = extract(root, key)
    roots = [r["first"] for r in dot.tails(text)]
    items = []
    local_products(text, set(roots), trees=items)
    require(len(roots) == len(items) == 4 and sorted(roots) == roots, "dot tree mismatch")
    data = ", ".join(expr(x) for x in items)
    return [
        f"def {name}Trees : DotTree.Trees := fun j => (#[{data}] : Array DotTree.Expr)[j]!",
        f"def {name}Roots : Nat → Nat := fun j => ({roots} : List Nat)[j]?.getD 0",
    ]

def check_archive(root):
    """Independently check waits even for the 476-instruction FP16 kernel."""
    from . import machine
    import subprocess
    summary = {}
    for key in dot.TEXT:
        rows, stats = certificate(root, key, "traceRows")
        proof = ["import Hcu.Check.DotWait", "open Hcu.Attention",
                 "set_option maxRecDepth 65536", "set_option maxHeartbeats 80000000", *rows,
                 """theorem sound (ok : (DotWait.check traceRows && traceRowsReject) = true) :
    DotWait.Safe traceRows ∧ traceRowsReject = true := by
  rw [Bool.and_eq_true] at ok
  exact ⟨DotWait.safe ok.1,ok.2⟩
#print axioms sound
theorem result : DotWait.Safe traceRows ∧ traceRowsReject = true := sound (by native_decide)
#print axioms result"""]
        source = "\n".join(proof) + "\n"
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, capture_output=True,
                              cwd=machine.ROOT, encoding="utf8", timeout=180)
        require(proc.returncode == 0, "dot wait proof failure")
        clean, closed = machine.dependencies(proc.stdout)
        stats.update(soundness_axioms=clean, closed_instance_axioms=closed)
        summary[key] = stats
    return summary


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    print(check_archive(cli.parse_args().root))
