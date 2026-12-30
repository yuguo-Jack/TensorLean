import Spec.TensorOps.Reduction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One row and one value component. Scores can already contain the
    bottom-right causal, length and sliding-window masks. -/
noncomputable section
namespace Hcu.Attention
open Finset

variable {n : ℕ}

def weight (z : WithBot ℝ) : ℝ :=
  if z = ⊥ then 0 else Real.exp (WithBot.unbotD 0 z)

theorem upstream (z : Spec.Tensor (WithBot ℝ) [n]) (v : Fin n → ℝ) :
    (∑ j, (Spec.Tensor.softmax z : Spec.Tensor ℝ [n]) j * v j) =
    (∑ j, weight (z j) * v j) / (∑ j, weight (z j)) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change weight (z j) / (∑ i, weight (z i)) * v j = _
  rw [div_mul_eq_mul_div]

structure State where
  shift : ℝ
  den : ℝ
  num : ℝ

def block (z : Fin n → WithBot ℝ) (v : Fin n → ℝ) (s : Finset (Fin n)) (m : ℝ) : State :=
  ⟨m, ∑ j ∈ s, weight (z j) * Real.exp (-m),
      ∑ j ∈ s, weight (z j) * Real.exp (-m) * v j⟩

def combine (a b : State) : State :=
  let c := max a.shift b.shift
  let x := Real.exp (a.shift-c)
  let y := Real.exp (b.shift-c)
  ⟨c,a.den*x+b.den*y,a.num*x+b.num*y⟩

theorem merge (z : Fin n → WithBot ℝ) (v : Fin n → ℝ) (s t : Finset (Fin n))
    (a b : ℝ) (dis : Disjoint s t) :
    combine (block z v s a) (block z v t b) = block z v (s ∪ t) (max a b) := by
  have scale (u m c : ℝ) :
      u * Real.exp (-m) * Real.exp (m-c) = u * Real.exp (-c) := by
    rw [mul_assoc, ← Real.exp_add, show -m+(m-c) = -c by ring]
  have scaleV (u m c x : ℝ) :
      u * Real.exp (-m) * x * Real.exp (m-c) = u * Real.exp (-c) * x := by
    rw [mul_right_comm, scale]
  simp only [combine,block,sum_union dis,Finset.sum_mul,scale,scaleV]

-- The partition witness may describe unequal or empty blocks. A repeated
-- key across blocks cannot satisfy the disjointness premise.
inductive Tiling : List (Finset (Fin n) × ℝ) → Finset (Fin n) → Prop where
  | nil : Tiling [] ∅
  | cons {s t : Finset (Fin n)} {m : ℝ} {xs} :
      Disjoint s t → Tiling xs t → Tiling ((s,m)::xs) (s ∪ t)

def online (z : Fin n → WithBot ℝ) (v : Fin n → ℝ) :
    List (Finset (Fin n) × ℝ) → State
  | [] => ⟨0,0,0⟩
  | (s,m)::xs => combine (block z v s m) (online z v xs)

theorem invariant (z : Fin n → WithBot ℝ) (v : Fin n → ℝ)
    {ys : List (Finset (Fin n) × ℝ)} {s : Finset (Fin n)} (h : Tiling ys s) :
      ∃ m, online z v ys = block z v s m := by
    induction h with
    | nil => exact ⟨0, by simp [online,block]⟩
    | cons dis _ ih =>
      obtain ⟨m,hm⟩ := ih
      rw [online, hm, merge _ _ _ _ _ _ dis]
      exact ⟨_,rfl⟩

def finishLSE (a : State) : WithBot ℝ :=
  if a.den = 0 then ⊥ else ↑(Real.log a.den + a.shift)

theorem lse (z : Fin n → WithBot ℝ) (v : Fin n → ℝ)
    (xs : List (Finset (Fin n) × ℝ)) (all : Tiling xs univ) :
    let keep := univ.filter (fun i => z i ≠ ⊥)
    finishLSE (online z v xs) = if keep.Nonempty then
      ↑(Real.log (∑ i ∈ keep, Real.exp (WithBot.unbotD 0 (z i)))) else ⊥ := by
  intro keep
  obtain ⟨m,hm⟩ := invariant z v all
  have e : (∑ i, weight (z i)) = ∑ i ∈ keep, Real.exp (WithBot.unbotD 0 (z i)) := by
    unfold keep
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (by intro i _; unfold weight; split <;> simp_all)
  rw [hm]
  simp only [finishLSE,block,← Finset.sum_mul,e]
  by_cases h : keep.Nonempty
  · have pos := Finset.sum_pos (fun i (_ : i ∈ keep) => Real.exp_pos (WithBot.unbotD 0 (z i))) h
    rw [ite_eq_left h, ite_eq_right (mul_pos pos (Real.exp_pos (-m))).ne',Real.log_mul pos.ne'
      (Real.exp_pos _).ne', Real.log_exp, add_assoc, neg_add_cancel, add_zero]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem equivalent (z : Spec.Tensor (WithBot ℝ) [n]) (v : Fin n → ℝ)
    (xs : List (Finset (Fin n) × ℝ)) (all : Tiling xs univ) :
    (online z v xs).num / (online z v xs).den =
    ∑ j, (Spec.Tensor.softmax z : Spec.Tensor ℝ [n]) j * v j := by
  obtain ⟨m,hm⟩ := invariant z v all
  rw [hm,upstream]
  simp only [block]
  have num : (∑ j, weight (z j) * Real.exp (-m) * v j) =
      (∑ j, weight (z j) * v j) * Real.exp (-m) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [num, ← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem empty (v : Fin n → ℝ) (xs : List (Finset (Fin n) × ℝ)) (all : Tiling xs univ) :
    (online (fun _ => ⊥) v xs).num / (online (fun _ => ⊥) v xs).den = 0 := by
  rw [equivalent _ _ _ all, upstream]
  simp [weight]

end Hcu.Attention
#print axioms Hcu.Attention.equivalent
#print axioms Hcu.Attention.empty

namespace Hcu.Attention
open Finset

variable {n : ℕ}

-- Differentiate one scalar output along an arbitrary real path. The
-- kept positions are fixed during differentiation, including the empty row.
theorem backward (s : Finset (Fin n)) (z v : Fin n → ℝ → ℝ)
    (dz dv : Fin n → ℝ) (x : ℝ)
    (hz : ∀ i ∈ s, HasDerivAt (z i) (dz i) x)
    (hv : ∀ i ∈ s, HasDerivAt (v i) (dv i) x) :
    let w := fun j => Real.exp (z j x)
    let den := ∑ j ∈ s, w j
    let out := (∑ j ∈ s, w j * v j x) / den
    HasDerivAt (fun t => (∑ j ∈ s, Real.exp (z j t) * v j t) /
                         (∑ j ∈ s, Real.exp (z j t)))
      (∑ j ∈ s, w j / den * ((v j x - out) * dz j + dv j)) x := by
  intro w den out
  by_cases h : s.Nonempty
  · have hd : den ≠ 0 := (Finset.sum_pos (fun i _ => Real.exp_pos (z i x)) h).ne'
    have hn : HasDerivAt (fun t => ∑ i ∈ s, Real.exp (z i t) * v i t)
        (∑ i ∈ s, (w i * dz i * v i x + w i * dv i)) x :=
      HasDerivAt.fun_sum fun i hi => (hz i hi).exp.fun_mul (hv i hi)
    have hz' : HasDerivAt (fun t => ∑ i ∈ s, Real.exp (z i t))
        (∑ i ∈ s, w i * dz i) x := HasDerivAt.fun_sum fun i hi => (hz i hi).exp
    let num := ∑ i ∈ s, w i * v i x
    have eq : ((∑ i ∈ s, (w i * dz i * v i x + w i * dv i)) * den -
          num * (∑ i ∈ s, w i * dz i)) / den^2 =
        ∑ i ∈ s, w i / den * ((v i x - out) * dz i + dv i) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _
      change _ = w i / den * ((v i x - num/den) * dz i + dv i)
      field_simp
      ring
    rw [← eq]
    exact hn.fun_div hz' hd
  · have zero := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [zero, Finset.sum_empty, zero_div]
    exact hasDerivAt_const x 0

theorem queryKey (q k : Fin n → ℝ → ℝ) (dq dk : Fin n → ℝ) (scale x : ℝ)
    (hq : ∀ i, HasDerivAt (q i) (dq i) x)
    (hk : ∀ i, HasDerivAt (k i) (dk i) x) :
    HasDerivAt (fun t => scale * ∑ i, q i t * k i t)
      (scale * ∑ i, (dq i * k i x + q i x * dk i)) x := by
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_sum fun i _ => (hq i).fun_mul (hk i)

end Hcu.Attention
#print axioms Hcu.Attention.backward
#print axioms Hcu.Attention.queryKey
