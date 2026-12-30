import Hcu.Check.Attention

namespace Hcu.Attention.Axis

def component (transposed : Bool) (part t : Nat) : Nat :=
  if transposed then 16*(t%4) + 4*part + t/4
  else 32*(part/2) + 4*(part%2) + 8*(t/4) + t%4

def axes (tr : Bool) (depth : Nat) : List Nat :=
  (List.range depth).flatMap fun i => (List.range 16).map (component tr i)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem sweep (tr : Bool) (n : Nat) (cases : n = 4 ∨ n = 8 ∧ tr = false) :
    (axes tr n).Perm (List.range (16*n)) := by
  rcases cases with h | ⟨h,h'⟩
  · subst n
    cases tr <;> decide +kernel
  · subst n; subst tr
    decide +kernel

-- The direct route loads eight consecutive halves per lane every
-- 32 elements. LDS B advances by 4096 bytes per such stripe.
theorem consecutive (part t : Nat) :
    component false part t = (64*(part/2))/2 + 8*(t/4) + 4*(part%2) + t%4 ∧
    component false part t = (4096*(part/2))/128 + 8*(t/4) + 4*(part%2) + t%4 := by
  simp only [component,Bool.false_eq_true,ite_false]
  omega

-- The transposed operand selects halves through the observed matrix read.
-- The corresponding A values come from four different score tiles.
def peer (lane d off t : Nat) :=
  Hcu.Exchange.route (4*d+lane/16+16*(t/4)) (2*off+t%4)

theorem transpose (lane d off t part : Nat) (hl : lane < 64) (hd : d < 4)
    (ho : off = 0 ∨ off = 2) (_ht : t < 16) :
    let p := peer lane d off t
    p.1 = 16*(t/4)+d+4*(t%4) ∧ p.2 = 2*(lane/16)+off/2 ∧
    component true part t = 16*(p.1%16/4) + 4*part + p.1/16 := by
  intro p
  have eq : p = (16*(t/4)+d+4*(t%4), 2*(lane/16)+off/2) := by
    unfold p peer Hcu.Exchange.route
    simp only [Prod.mk.injEq]
    omega
  rw [eq]
  simp [component]
  omega

end Hcu.Attention.Axis
