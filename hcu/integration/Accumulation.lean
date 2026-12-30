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

#print axioms rounded
end Hcu.Accumulation
