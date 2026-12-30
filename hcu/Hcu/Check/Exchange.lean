import Std

namespace Hcu.Exchange
set_option maxHeartbeats 4000000

/-- Candidate ds_read_m32x16_b16_alt routing. The address comes from
the selected peer, and each participating lane supplies eight halves. -/
def route (lane j : Nat) : Nat × Nat :=
  (16*(lane/16) + lane%16/4 + 4*(j%4), 2*(lane%4) + j/4)

def inverse (peer c : Nat) : Nat × Nat :=
  (16*(peer/16) + 4*(peer%4) + c/2, peer%16/4 + 4*(c%2))

theorem decode (l j : Nat) (hl : l < 64) (hj : j < 8) :
    (route l j).1 < 64 ∧ (route l j).2 < 8 ∧
      inverse (route l j).1 (route l j).2 = (l,j) := by
  have h : ∀ l : Fin 64, ∀ j : Fin 8,
      (route l j).1 < 64 ∧ (route l j).2 < 8 ∧
        inverse (route l j).1 (route l j).2 = (l.val,j.val) := by decide +kernel
  exact h ⟨l,hl⟩ ⟨j,hj⟩

theorem encode (p c : Nat) (hp : p < 64) (hc : c < 8) :
    (inverse p c).1 < 64 ∧ (inverse p c).2 < 8 ∧
      route (inverse p c).1 (inverse p c).2 = (p,c) := by
  have h : ∀ p : Fin 64, ∀ c : Fin 8,
      (inverse p c).1 < 64 ∧ (inverse p c).2 < 8 ∧
        route (inverse p c).1 (inverse p c).2 = (p.val,c.val) := by decide +kernel
  exact h ⟨p,hp⟩ ⟨c,hc⟩

theorem unique {l j r k : Nat} (hl : l < 64) (hj : j < 8) (hr : r < 64) (hk : k < 8)
    (eq : route l j = route r k) : (l,j) = (r,k) := by
  have h := (decode l j hl hj).2.2
  rw [eq] at h
  exact h.symm.trans (decode r k hr hk).2.2

def gather (active : Nat → Bool) (addr val old : Nat → Nat) (l : Nat) : Nat :=
  let p := addr l / 4 % 64
  if active l then (if active p then val p else 0) else old l

theorem shuffled (active : Nat → Bool) (addr val old : Nat → Nat) (l p : Nat)
    (a : active l = true) (idx : addr l / 4 % 64 = p) :
    gather active addr val old l = if active p then val p else 0 := by
  simp [gather,a,idx]

end Hcu.Exchange
