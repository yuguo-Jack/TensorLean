import unittest

from hcu_verify import Unsupported, dot_wait
from hcu_verify.pipeline import check_lean


class DotGrid(unittest.TestCase):
    def test_dependencies(self):
        # A zero-valued EXEC takes the jump and skips the wait. Both
        # syntactic branch arms are included in the hazard analysis.
        lines = [
            "global_load_dwordx4 v[8:11], v[1:2], off",
            "s_cbranch_execz 1",
            "s_waitcnt vmcnt(0)",
            "v_mov_b32_e32 v1, v11",
            "s_endpgm",
        ]
        addresses = [0, 8, 12, 16, 20]
        rows = dot_wait.annotate(lines, addresses)
        self.assertEqual(dot_wait.hazards(rows), [(3, 4*267+1)])
        lines[1] = "s_nop 0"
        self.assertFalse(dot_wait.hazards(dot_wait.annotate(lines, addresses)))
        lines[2] = "s_waitcnt lgkmcnt(0)"
        self.assertTrue(dot_wait.hazards(dot_wait.annotate(lines, addresses)))
        lines[2] = "s_waitcnt vmcnt(1)"
        with self.assertRaises(Unsupported):
            dot_wait.annotate(lines, addresses)
        lines[2] = "s_cbranch_scc1 -2"
        with self.assertRaises(Unsupported):
            dot_wait.annotate(lines, addresses)

    def test_register_tuples(self):
        self.assertEqual(dot_wait.regs("v_pk_mul_f32 v[2:3], s4, v[5:6]"),
                         [258, 259, 4, 261, 262])
        with self.assertRaises(Unsupported):
            dot_wait.regs("s[15:14]")
        with self.assertRaises(Unsupported):
            dot_wait.regs("v256")

    def test_soundness(self):
        check_lean("""import Hcu.Check.DotWait
import Hcu.Check.DotGrid
open Hcu.Attention DotGrid
def demo : DotWait.Code :=
  #[⟨[256],[1025],0,[1],[]⟩,⟨[],[],1,[2],[1025]⟩,⟨[256],[],0,[],[]⟩]
def wronglyDrained := demo.set! 1 { demo[1]! with drain := 2 }
def omitted := demo.set! 1 { demo[1]! with incoming := [] }
def badBranch := demo.set! 0 { demo[0]! with next := [1,2] }
def base : Base := fun p => if p = 2 then 1024 else 4096
def out : Result := fun i k => UInt8.ofNat (i*4+k)
def after := [(20,2,0),(21,0,16),(22,2,4)].foldl (update base out) (fun _ => 99)
theorem result :
    DotWait.Safe demo ∧ DotWait.check wronglyDrained = false ∧
    DotWait.check omitted = false ∧ DotWait.check badBranch = false ∧
    Writer true 2044 = ⟨1,1,248⟩ ∧ store true 2044 = 830 ∧
    Writer false 1020 = ⟨1,0,248⟩ ∧ store false 1020 = 478 ∧
    after 1023 = 99 ∧ after 1024 = 0 ∧ after 1031 = 7 ∧
    after 1032 = 99 ∧ after 4112 = 99 := by
  exact ⟨DotWait.safe (by decide +kernel), by decide +kernel⟩
#print axioms result
""")
