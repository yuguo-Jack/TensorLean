import Hcu.Spec.Copy

namespace Hcu.Copy
open Gfx938

-- Certificates have exactly one slot per lane. None (execution stuck) is
-- different from some {} (a lane with no accesses).
def observations (p : List Nat) (cap : Nat) := (List.range cap).map (execute p)
def target (cap n : Nat) := (List.range cap).map (fun i => some (expected n i))

theorem sound (p : List Nat) (cap n : Nat) (launch : cap = 64 ∨ cap = 128) (size : n ≤ cap)
    (cert : List (Option Trace)) (replay : observations p cap = cert)
    (coverage : cert = target cap n) : Root p cap n := by
  have lanes : ∀ i, i < cap → execute p i = some (expected n i) := by
    intro i hi
    have h := congrArg (fun l => l[i]?) (replay.trans coverage)
    simpa [observations, target, List.getElem?_map, List.getElem?_range, hi] using h
  have footprint : ∀ x y, Layout cap x y → ∀ i r w,
      Transfer p cap x y i r w ↔ i < n ∧ r = x+4*i ∧ w = y+4*i := by
    intro x y layout i r w
    by_cases hi : i < cap
    · have hx := Nat.mod_eq_of_lt (show x+4*i < 2^64 by have := layout.fitsX; omega)
      have hy := Nat.mod_eq_of_lt (show y+4*i < 2^64 by have := layout.fitsY; omega)
      by_cases h : i < n <;> simp [Transfer, hi, lanes i hi, expected, h]
      constructor
      · rintro ⟨a, b, ⟨rfl, rfl⟩, ha, hb⟩
        exact ⟨ha.trans hx, hb.trans hy⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨_, _, ⟨rfl, rfl⟩, hx.symm, hy.symm⟩
    · have h : ¬ i < n := by omega
      simp [Transfer, hi, h]
  refine ⟨launch, size, lanes, footprint, ?_, ?_, ?_, ?_⟩
  · intro x y l i r w tr
    obtain ⟨_, rfl, rfl⟩ := (footprint x y l i r w).mp tr
    have := l.alignedX
    have := l.alignedY
    omega
  · intro x y l i j r s u v t1 t2
    obtain ⟨_, rfl, rfl⟩ := (footprint x y l i r u).mp t1
    obtain ⟨_, rfl, rfl⟩ := (footprint x y l j s v).mp t2
    have := l.separate
    omega
  · intro x y l m
    refine ⟨fun w => if y ≤ w ∧ (w-y)%4 = 0 ∧ (w-y)/4 < n then m (x+(w-y)) else m w, ?_, ?_⟩
    · intro i r w tr
      obtain ⟨hi, rfl, rfl⟩ := (footprint x y l i r w).mp tr
      dsimp
      rw [ite_eq_left (by omega), show y+4*i-y = 4*i by omega]
    · intro w hw
      dsimp
      rw [ite_eq_right]
      intro h
      exact hw ⟨(w-y)/4, x+4*((w-y)/4), (footprint x y l _ _ _).mpr ⟨h.2.2, rfl, by omega⟩⟩
  · intro x y l m out committed
    have unchanged : ∀ w, (∀ i, i < n → w ≠ y+4*i) → out w = m w := by
      intro w hn
      apply committed.2
      rintro ⟨i, r, tr⟩
      obtain ⟨hi, _, hw⟩ := (footprint x y l i r w).mp tr
      exact hn i hi hw
    refine ⟨?_, ?_, ?_, unchanged⟩
    · intro i hi
      exact committed.1 i _ _ ((footprint x y l i _ _).mpr ⟨hi, rfl, rfl⟩)
    · intro i hi _
      apply unchanged
      intro j hj
      omega
    · intro i hi
      apply unchanged
      intro j hj
      have := l.separate
      omega

theorem refute (p : List Nat) (cap n lane : Nat) (t : Trace) (hi : lane < cap)
    (ran : execute p lane = some t) (bad : t ≠ expected n lane) : ¬ Root p cap n := by
  intro h
  exact bad (Option.some.inj (ran.symm.trans (h.lanes lane hi)))

end Hcu.Copy
