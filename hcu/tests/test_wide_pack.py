import unittest

from hcu_verify.pipeline import check_lean


class WidePackTest(unittest.TestCase):
    def test_visits_and_payload_protection(self):
        check_lean("""import Hcu.Check.WidePack
open Hcu.Attention
open Hcu.Attention.WidePack
def flow : Sync.Graph := #[.edge 1 1, .edge 2 2, .edge 3 3, .edge 4 4, .halt]
def r : Pack.Route := ⟨4,12,3,10,11,0,6,1,7⟩
def code : Raw.Code :=
  #[Pack.low r,Pack.upper r,0x80050001,Pack.join r,Raw.two 0xdc708000 0x7f0c02]
def b : Group := ⟨0,4,4,2,#[r]⟩
theorem result :
    Pack.Payload code r ∧
    row code b 0 r = true ∧ rejects code [b] = true ∧
    row code b 1 r = false ∧ valid code flow b = false ∧
    row (code.set! 2 0x7e140280) b 0 r = false ∧
    row (code.set! 2 0x807e0001) b 0 r = false ∧
    stable (code.set! 2 0x7e040280) 1 4 2 = false ∧
    linearIn flow 1 4 = true ∧
    linearIn (flow.set! 0 (.edge 1 3)) 1 4 = false ∧
    linearIn (flow.set! 4 (.edge 4 3)) 1 4 = false ∧
    offset 3 15 1 = 254 ∧ offset 2 7 0 = 120 := by
  exact ⟨Pack.payload (by decide +kernel),by decide +kernel⟩
#print axioms result
""")

    def test_causal_tail(self):
        check_lean("""import Hcu.Check.CausalTail
open Hcu.Attention
open Hcu.Attention.CausalTail
def g : Sync.Graph := #[.edge 1 1, .edge 2 2, .edge 1 3, .halt]
def c : Raw.Code := #[0xbf800000, 0x7e060280, 0xbf800000, 0xbf810000]
def d : Dep := (0,3,322)
theorem result :
    Reaching c g d ∧
    valid (c.set! 2 0x7e840280) g d = false ∧
    valid (c.set! 1 (Raw.two 0xffd40040 0)) g d = false ∧
    valid (c.set! 1 (Raw.two 0xd9fe0000 0x40000000)) g d = false ∧
    valid (c.set! 1 0xbe800080) g (0,3,0) = false ∧
    valid c (g.set! 0 (.edge 1 3)) (1,3,322) = false ∧
    (∀ t, t < 256 → (enabled 0 t = true ↔ t = 0 ∨ t = 16 ∨ t = 32 ∨ t = 48)) ∧
    address 0xfffffff0 1 0 48 15 1 = 0x1000101ee ∧
    target 0xfffffff0 1 128 127 = 0x1000101ee ∧
    enabled 0 49 = false ∧ enabled 2 255 = true ∧
    halfWord 0x8123ffff 0 = 0xffff ∧ halfWord 0x8123ffff 1 = 0x8123 ∧
    guards #[] = false ∧ replay #[] = none := by
  exact ⟨reaching (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,fun _ => last,by decide +kernel⟩
#print axioms result
""")
