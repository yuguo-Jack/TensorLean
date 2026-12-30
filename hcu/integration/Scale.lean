import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d
import Mathlib.Tactic.Ring

noncomputable section
namespace Hcu.Scale
open Spec Finset
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_fp8_gemm_1d1d sm90_fp8_gemm_1d2d sm100_fp8_fp4_gemm_1d1d

variable {M N K G : ℕ} {Ks : Fin G → ℕ}

/-- One unscaled dot per group, followed by one pair of scales.
    Only the in-range part of the last group contributes. -/
def grouped (a b : Fin K → ℝ) (sa sb : ℕ → ℝ) : ℝ :=
  ∑ g ∈ range ((K+127)/128), (sa g * sb g) *
    ∑ k : Fin K with k.val/128 = g, a k * b k

theorem regroup (a b : Fin K → ℝ) (sa sb : ℕ → ℝ) :
    (∑ k : Fin K, (a k * sa (k.val/128)) * (b k * sb (k.val/128))) =
      grouped a b sa sb := by
  unfold grouped
  simp_rw [sum_filter,mul_sum,mul_ite_zero]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (k.val/128)]
  · simp only [↓reduceIte]
    ring
  · intro g _ ne
    exact ite_eq_right (Ne.symm ne)
  · intro bad
    simp only [mem_range] at bad
    omega

set_option maxHeartbeats 1000000 in
theorem rowScale (x : sm90_fp8_gemm_1d1d.Fp8In ℝ M N K G Ks .normal)
    (d : Tensor ℝ [1,M,N]) (i : Fin M) (j : Fin N) :
    let y := (sm90_fp8_gemm_1d1d_impl_spec .normal M N K G Ks).f_machine d x
    y 0 i j = d 0 i j + grouped (x.codes.a i) (x.codes.b j)
      (fun g => Tensor.getAtOr x.sfa [i.val,g] 0)
      (fun g => Tensor.getAtOr x.sfb [j.val,g] 0) := by
  intro y
  rw [← regroup]
  rfl

set_option maxHeartbeats 1000000 in
theorem tileScale (x : sm90_fp8_gemm_1d2d.Fp8In ℝ M N K G .normal)
    (d : Tensor ℝ [1,M,N]) (i : Fin M) (j : Fin N) :
    let y := (sm90_fp8_gemm_1d2d_impl_spec .normal M N K G).f_machine d x
    y 0 i j = grouped (x.codes.a i) (x.codes.b j)
      (fun g => Tensor.getAtOr (x.sfa 0) [i.val,g] 0)
      (fun g => Tensor.getAtOr (x.sfb 0) [j.val/128,g] 0) := by
  intro y
  rw [← regroup]
  rfl

def packed {R W : ℕ} (s : Tensor ℕ [R,W]) (i g : ℕ) : ℝ :=
  (2 : ℝ) ^ (((Tensor.getAtOr s [i,g/4] 0 / 256 ^ (g%4) % 256 : ℕ) : ℤ) - 127)

theorem scaleAt {R W : ℕ} (s : Tensor ℕ [R,W]) (i k : ℕ) :
    sfScale s 128 0 i k = packed s i (k/128) := by
  unfold sfScale packed
  rw [Nat.zero_add,show k/(4*128) = k/128/4 by omega]

set_option maxHeartbeats 2000000 in
theorem packedScale {A : ℕ} (x : Fp8Fp4In ℝ M N K G Ks .normal 128 128 A)
    (d : Tensor ℝ [1,M,N]) (i : Fin M) (j : Fin N) :
    let y := (sm100_fp8_fp4_gemm_1d1d_impl_spec .normal M N K G Ks 128 128 A true).f_machine d x
    let alpha : ℝ := if let .scaleByAlpha v := x.codes.epilogue then v else 1
    y 0 i j = d 0 i j + alpha * grouped (x.codes.problem.a i) (x.codes.problem.b j)
      (packed (x.sfa 0) i.val) (packed (x.sfb 0) j.val) := by
  intro y alpha
  rw [← regroup]
  simp_rw [← scaleAt]
  cases he : x.codes.epilogue <;>
    simp only [y,alpha,sm100_fp8_fp4_gemm_1d1d_impl_spec,he] <;> rfl

end Hcu.Scale
#print axioms Hcu.Scale.rowScale
#print axioms Hcu.Scale.tileScale
#print axioms Hcu.Scale.packedScale
