import Mathlib.Data.Rat.Floor
import Reconstruct.Numerics.Fold
import Reconstruct.Numerics.StandardModel
import Spec.Numerics.FloatFormat

/-!
Conditional numerical bridge. No PTX fusedDotAdd implementation, no
assumption of 25 internal bits. Each step is the HCU grouping actually
being justified. The output premise excludes overflow and nonfinite data.
-/
namespace Hcu.Accumulation
open Spec.Numerics

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

def growth (n : ℕ) (rel absFloor scale : K) : K :=
  ((1+rel)^n - 1)*scale + n*(1+rel)^n*absFloor

theorem rounded (n : ℕ) (reference observed magnitudes : ℕ → K)
    (rel absFloor out : K) (rel0 : 0 ≤ rel) (abs0 : 0 ≤ absFloor)
    (init : reference 0 = 0) (acc : observed 0 = 0)
    (terms : ∀ k < n, |reference (k+1) - reference k| ≤ magnitudes k)
    (localBound : ∀ k < n, |observed (k+1) - (observed k + (reference (k+1) - reference k))| ≤
      rel * (|observed k| + magnitudes k) + absFloor)
    (write : out = FloatFormat.bf16.round (observed n)) :
    |out - reference n| ≤
      (2 ^ (-(FloatFormat.bf16.p : ℤ)) * |observed n| +
       2 ^ (FloatFormat.bf16.emin - FloatFormat.bf16.p)) +
      growth n rel absFloor (∑ k ∈ Finset.range n, magnitudes k) := by
  have fold := ErrorBound.sumFold_error n reference observed magnitudes 0 0 rel absFloor
    rel0 abs0 (by simp [init,acc]) (by simp [init]) terms localBound
  have cast := ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin (observed n)
  refine le_trans (abs_sub_le out (observed n) (reference n)) (add_le_add ?_ ?_)
  · rw [write]
    exact cast
  · simpa only [growth,mul_zero,zero_add] using fold

-- The inputs to this model are already decoded. Each block contributes
-- its exact dot to C, followed by one fp32 rounding, and the final store
-- rounds once to bf16. Instantiating width = 8 tests the 8+8 hypothesis.
noncomputable section
open Finset

def group (f : ℕ → K) (width k : ℕ) := ∑ i ∈ range width, f (width*k+i)

def partialSum (f : ℕ → K) (width k : ℕ) := ∑ i ∈ range (width*k), f i

def grouped (f : ℕ → K) (width : ℕ) : ℕ → K
  | 0 => 0
  | k+1 => FloatFormat.fp32.round (grouped f width k + group f width k)

def rel32 : K := 2 ^ (-(FloatFormat.fp32.p : ℤ))
def floor32 : K := 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p)
def rel16 : K := 2 ^ (-(FloatFormat.bf16.p : ℤ))
def floor16 : K := 2 ^ (FloatFormat.bf16.emin - FloatFormat.bf16.p)

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem partialSum_step (f : ℕ → K) (width k : ℕ) :
    partialSum f width (k+1) - partialSum f width k = group f width k := by
  unfold partialSum group
  rw [Nat.mul_succ, sum_range_add,add_sub_cancel_left]

-- All terms on the RHS use only input values and the grouping, so no
-- observed device partial sums or user-provided per-step bounds are needed.
theorem groupedError (f : ℕ → K) (width n : ℕ) :
    let S := ∑ k ∈ range n, |group f width k|
    let E := growth n rel32 floor32 S
    let exact := partialSum f width n
    |FloatFormat.bf16.round (grouped f width n) - exact| ≤
      E + (rel16 * (|exact| + E) + floor16) := by
  intro S E exact
  have rel : (0 : K) ≤ rel32 := (zpow_pos (by norm_num) _).le
  have floor : (0 : K) ≤ floor32 := (zpow_pos (by norm_num) _).le
  have step (k : ℕ) (_hk : k < n) :
      |grouped f width (k+1) -
        (grouped f width k + (partialSum f width (k+1) - partialSum f width k))| ≤
      rel32 * (|grouped f width k| + |group f width k|) + floor32 := by
    rw [partialSum_step, grouped]
    exact (ErrorBound.abs_roundTo_sub_le FloatFormat.fp32.p FloatFormat.fp32.emin _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) rel) le_rfl)
  have zero : partialSum f width 0 = 0 := by simp [partialSum]
  have fold := ErrorBound.sumFold_error n (partialSum f width) (grouped f width)
      (fun k => |group f width k|) 0 0 rel32 floor32 rel floor
      (by simp [zero,grouped]) (by simp [zero]) (by intro k _; rw [partialSum_step]) step
  have err : |grouped f width n - exact| ≤ E := by
    simpa only [E,S,exact,growth,mul_zero,zero_add] using fold
  have sz : |grouped f width n| ≤ |exact| + E := by
    have tr := abs_add_le exact (grouped f width n - exact)
    rw [add_sub_cancel] at tr
    exact tr.trans (add_le_add le_rfl err)
  have cast := ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin
    (grouped f width n)
  have r : (0 : K) ≤ rel16 := (zpow_pos (by norm_num) _).le
  rw [add_comm E]
  exact (abs_sub_le _ (grouped f width n) _).trans (add_le_add
    (cast.trans (add_le_add (mul_le_mul_of_nonneg_left sz r) le_rfl)) err)

-- Column 8 of the archived cancellation experiment. Physical product
-- slots 0, 1 and 8 map to logical positions 0, 1 and 16.
def witness (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then 1 / 16777216 else if i = 8 then -1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem distinguish :
    FloatFormat.bf16.round (grouped witness 8 2) = 0 ∧
    FloatFormat.bf16.round (grouped witness 16 1) = 1 / 16777216 := by
  decide +kernel

#print axioms distinguish
end

#print axioms groupedError
#print axioms rounded
end Hcu.Accumulation
