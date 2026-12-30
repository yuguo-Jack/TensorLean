"""The trusted checker must not accept decoder holes as instructions."""

import subprocess
import unittest

from hcu_verify import Unsupported, machine
from hcu_verify.dispatch import DATA, ENTRY

from hcu_verify.pipeline import check_lean


class GfxTests(unittest.TestCase):
    def test_interleaved_tasks(self):
        check_lean("""import Hcu.Sem.Parallel
open Hcu.Parallel
def plus : Op Nat Nat := fun x =>
  if x < 2 then .ok (.inl (x+1)) else .ok (.inr x)
def p : Pool Nat Nat := [.live 3 0,.live 2 1]
def q : Pool Nat Nat := [.live 3 0,.live 1 2]
def t : Pool Nat Nat := [.live 2 1,.live 1 2]
theorem result :
    Step plus p q ∧ Step plus q t ∧
    (∀ ys, Reaches plus t ys → ys.map (value plus) = [.ok 2,.ok 2]) ∧
    (∀ f, Legal plus f → f p = [.ok 2,.ok 2]) ∧
    run plus 2 0 = .error "parallel task fuel exhausted" := by
  refine ⟨Step.pick [.live 3 0] [] 2 1,Step.pick [] [.live 1 2] 3 0,?_,?_,rfl⟩
  · intro ys path
    rw [← Hcu.Parallel.unique _ path]
    rfl
  · intro f sched
    rw [deterministic _ sched]
    rfl
#print axioms result
""")

    def test_wave_schedule(self):
        check_lean("""import Hcu.Gfx.Order
open Hcu.Gfx.Order
def atBarrier (rd wr out : Nat) : Round :=
  ⟨0,some 8, [⟨0,some 8,rd,wr,out⟩, ⟨1,some 8,1,2,128⟩,
              ⟨2,some 8,1,4,256⟩, ⟨3,some 8,1,8,512⟩]⟩
def halt : Round := ⟨0,none,(List.range 4).map (fun l => ⟨l,none,0,0,0⟩)⟩
def ok := atBarrier 1 16 64
theorem result :
    audit 1 1 [ok,halt] = true ∧
    audit 1 1 [atBarrier 2 16 64,halt] = false ∧
    audit 1 1 [atBarrier 1 4 64,halt] = false ∧
    audit 1 1 [atBarrier 1 16 128,halt] = false ∧
    audit 1 2 [ok,ok,halt] = false ∧
    audit 1 1 [halt,ok] = false ∧
    audit 1 0 [ok] = false ∧
    audit 1 1 [{ok with pc := some 12},halt] = false ∧
    audit 2 1 [ok,halt,halt] = false := by decide +kernel
#print axioms result
""")

    def test_decoder(self):
        check_lean("""import Hcu.Gfx.Decode
open Hcu.Gfx
theorem result :
    stream 1 [0xc00a0602,32] = true ∧
    stream 2 [0xc00a0602,32] = false ∧
    stream 1 [0xc00a0602] = false ∧
    stream 1 [0xbebc00ff] = false ∧
    stream 1 [0xffffffff] = false ∧
    stream 1 [0xffd4003d,0x04f683b1] = true ∧
    stream 1 [0xffd4003d,0x04f283b1] = false ∧
    target 10 65525 = some 0 ∧ target 10 65524 = none ∧
    (parse #[0xbf820001,0xc00a0602,32,0xbf810000]).toOption.isNone = true ∧
    (parse #[0xbf820002,0xc00a0602,32,0xbf810000]).toOption.isSome = true := by
  decide +kernel
#print axioms result
""")

    def test_closed_execution(self):
        code = machine.body(bytes.fromhex((DATA / "kernel.hex").read_text()), ENTRY)
        launch = dict(shape=[64, 256, 128, 0, 64], grid=128, tiles=[[1, 0, 0, 0, 0]])
        src = machine.source(code, [launch], False).split("theorem sound")[0]
        # Mutate real instructions on the K=128 path, including a validly
        # encoded substitution of the second A fragment for the first.
        for pc, before, after in (
            (0x2208, 0xBF8CC07F, 0xBF8C017F),
            (0x2794, 0xBF8C0F70, 0xBF8C0F71),
            (0x2798, 0xBF8A0000, 0xBF8C0F70),
            (0x2EDC, 0xBF8CC07F, 0xBF8CC17F),
            (0x2EEC, 0x04F683B1, 0x04F683B3),
        ):
            i = pc - 0x2200
            self.assertEqual(int.from_bytes(code[i : i + 4], "little"), before)
            src += f"#guard !check (program.set {i // 4} {after}) input0 jobs0\n"
        # Run the same four real wave programs and all CTAs in reverse
        # order. Results must return to their task slots before joining.
        src += """open Hcu.Parallel
def backwards {α β : Type} (op : Op α β) : Scheduler α β :=
  fun tasks => (tasks.reverse.map (value op)).reverse
def other : Result Memory := do
  let code ← parse program.toArray
  let w : Waves := fun _ _ => backwards (instruction input0 code)
  grid input0 (backwards (generation input0 w))
#guard match other with
  | .ok m => conforms input0 jobs0 m
  | .error _ => false
"""
        src += "#guard accepted\n#guard !check program input0 []\n"
        src += "#guard !check program input0 [(0,0,0,0,0)]\n"
        proc = subprocess.run(
            machine.backend(),
            input=src,
            cwd=machine.ROOT,
            capture_output=True,
            encoding="utf8",
            timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_reject_extra_axioms(self):
        for dep in ("sorryAx", "other._native.native_decide.ax_1_1", "propext"):
            with self.assertRaises(machine.Invalid):
                machine.dependencies(
                    "'sound' depends on axioms: [propext]\n"
                    f"'result' depends on axioms: [propext, {dep}]"
                )

    def test_reject_source_injection(self):
        bad = dict(shape=[64, 256, 128, 0, 64], grid=128, tiles=[["0] --", 0, 0, 0, 0]])
        with self.assertRaises(Unsupported):
            machine.source(b"", [bad], False)
