"""Rebuild the nine machine instances and apply the finite BF16 theorem.

Run from hcu after tools/integrate.py with the matching specs checkout.
No generated evidence or external assembly is read as Lean source.
"""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from hcu_verify import dispatch, machine, whole  # noqa: E402
from hcu_verify.capture import require  # noqa: E402
from hcu_verify.pipeline import ALLOWED  # noqa: E402

BRIDGE = """

open Hcu Hcu.Masked Hcu.Masked.Packet
def OutputBudget (ws : List Nat) (a : Gfx.Input) :=
  ∀ (u : RawValues) (g : Fin 2) (i : Fin a.shape.m) (j : Fin a.n),
  i.val < Grid.valid a.shape g →
  AlignmentBudget a g i j ws u ∧ WordBudget a g i j ws u ∧ TraceBudget a g i j ws u ∧
  ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧ ∃ packet, Gfx.cell a mem g i j = some packet ∧
    ∀ perm : Equiv.Perm (Fin a.k),
    (let y := result a (decode u) perm 8 g i j packet
     let B := uniform a (decode u) g i j (16*a.shape.depth)
     |y - sm90 a (decode u) g i j| ≤ B ∧ |y - sm100 a (decode u) g i j| ≤ B)

theorem attachBudget {ws a jobs} (h : Gfx.check ws a jobs = true) :
    OutputBudget ws a := by
  intro u g i j act
  exact ⟨finiteAligned a g i j h u act,finiteWord a g i j h u act,finiteTrace a g i j h u act,finiteEight a g i j h u act⟩
#print axioms attachBudget
"""


def instances():
    data = dispatch.DATA
    obj = bytes.fromhex((data / "kernel.hex").read_text())
    asm = (data / "kernel.asm").read_text()
    code, _ = whole.compile_rows(obj, asm, whole.ENTRY, archived=True)
    launches = [
        whole.trace(code, case, 128 if i < 6 else 1)
        for i, case in enumerate(whole.CASES)
    ]
    yield "Prefetch", obj, whole.ENTRY, launches, False
    image, _, _, small, _, _ = dispatch.load(None)
    run = whole.trace(small, whole.CASES[4], 128, barriers=(0x570, 0x92C, 0x1B0))
    yield "SmallM", image, dispatch.SMALL, [run], True


def source():
    root = ROOT / "integration"
    num = (root / "Accumulation.lean").read_text(encoding="utf8")
    packet = (root / "Packet.lean").read_text(encoding="utf8")
    marker = "-- Insert the checked Accumulation.lean definitions here."
    require(packet.count(marker) == 1, "numeric integration marker")
    cast = (root / "Cast.lean").read_text(encoding="utf8")
    src = packet.replace(marker, num + "\n" + cast) + BRIDGE
    for name, obj, entry, launches, small in instances():
        n = len(launches)
        require(n == (1 if small else 8), "launch inventory")
        stream = machine.source(machine.body(obj, entry), launches, small)
        declarations, sep, _ = stream.partition("theorem sound")
        require(
            sep and declarations.startswith("import Hcu.Gfx.Correct\n"),
            "machine declarations",
        )
        src += "\nnamespace " + name + "\n" + declarations.split("\n", 1)[1]
        goal = " ∧ ".join(f"OutputBudget program input{i}" for i in range(n))
        src += f"theorem checkBound (ok : accepted = true) : {goal} := by\n"
        if n > 1:
            pattern = "a0"
            for i in range(1, n):
                pattern = f"⟨{pattern},a{i}⟩"
            terms = ",".join(f"attachBudget a{i}" for i in range(n))
            src += "  simp only [accepted, Bool.and_eq_true] at ok\n"
            src += f"  obtain {pattern} := ok\n  exact ⟨{terms}⟩\n"
        else:
            src += "  unfold accepted at ok\n  exact attachBudget ok\n"
        src += "#print axioms checkBound\n"
        src += f"theorem result : {goal} := checkBound (by native_decide)\n"
        src += f"#print axioms result\nend {name}\n"
    return src


def inspect(log):
    closed = {"Prefetch.result", "SmallM.result"}
    expected = (
        closed
        | {
            "Hcu.Accumulation." + s
            for s in ("rounded", "groupedError", "traceError", "lostBit", "distinguish", "Alignment.witness", "Alignment.trace")
        }
        | {
            "Hcu.Masked.Packet." + s
            for s in (
                "decodedError",
                "eight",
                "inactive",
                "finiteEight",
                "finiteTrace",
                "storedBound",
                "physicalSlot",
                "finiteWord",
                "finiteAligned",
                "edgeCases",
            )
        }
        | {"attachBudget", "Prefetch.checkBound", "SmallM.checkBound"}
    )
    seen = set()
    for line in log.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(match is not None, "unexpected Lean diagnostics: " + line[:250])
        name, values = match.groups()
        require(name in expected and name not in seen, "unexpected theorem " + name)
        seen.add(name)
        extra = set(values.split(", ")) - ALLOWED
        permitted = {"result._native.native_decide.ax_1_1"} if name in closed else set()
        require(extra == permitted, "unexpected trust dependency for " + name)
    require(seen == expected, "missing proof")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", required=True, type=Path, help="new output directory")
    args = cli.parse_args()
    require(not args.out.exists(), "output directory already exists")
    src = source()
    run = subprocess.run(
        machine.backend(),
        input=src,
        cwd=ROOT.parent / "specs",
        capture_output=True,
        encoding="utf8",
        env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")),
        timeout=1200,
    )
    require(not run.returncode, (run.stdout + run.stderr)[-1500:])
    inspect(run.stdout)
    args.out.mkdir(parents=True)
    (args.out / "GridBounds.lean").write_bytes(src.encode())
    (args.out / "grid-bounds.txt").write_bytes(run.stdout.encode())
    print("PASS: finite BF16 aligned and grouped bounds on 8 prefetch and 1 small_m launches")
    print("GridBounds.lean", sha256(src.encode()).hexdigest())


if __name__ == "__main__":
    main()
