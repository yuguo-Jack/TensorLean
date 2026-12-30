import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Hcu.Split
open Spec Finset
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm

variable {M N K S : ℕ}

-- Empty and uneven splits are allowed. Telescope segment sums by
-- prefix endpoints, without assuming a uniform length for any CTA.
theorem segments (v : Tensor.Varlen S K) (lo : v.cu 0 = 0) (hi : v.cu (Fin.last S) = K)
    (f : Fin K → ℝ) :
    (∑ s, ∑ k, f (v.row s k)) = ∑ k, f k := by
  let g (i : ℕ) := if h : i < K then f ⟨i,h⟩ else 0
  have cv (k : Fin K) : g k.val = f k := by simp [g,k.isLt]
  let F (s : Fin (S+1)) := ∑ k ∈ range (v.cu s), g k
  have part (s : Fin S) :
      (∑ k, f (v.row s k)) = F s.succ - F s.castSucc := by
    have h : v.cu s.castSucc ≤ v.cu s.succ := v.mono (Fin.castSucc_le_succ s)
    have e : v.cu s.succ = v.cu s.castSucc + v.len s := by
      change v.cu s.succ = v.cu s.castSucc + (v.cu s.succ - v.cu s.castSucc)
      exact (Nat.add_sub_of_le h).symm
    unfold F
    rw [e,sum_range_add,add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun k _ => (cv (v.row s k)).symm)
  have telescope : (∑ s : Fin S, (F s.succ - F s.castSucc)) =
      F (Fin.last S) - F 0 := by
    have h := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
    rw [sum_sub_distrib]
    linear_combination h
  simp_rw [part]
  rw [telescope]
  unfold F
  rw [lo,hi,range_zero,sum_empty,sub_zero,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => cv k

set_option maxHeartbeats 1500000 in
theorem prenorm (x : HcPrenormIn ℝ M N K S) (ok : x.Valid)
    (i : Fin M) (j : Fin N) :
    let a := (sm90_tf32_hc_prenorm_gemm_impl_spec M N K S).f_math () x
    let b := (sm100_tf32_hc_prenorm_gemm_impl_spec M N K S).f_math () x
    a = b ∧ (∑ s, a.d s i j) = (∑ t, x.a i t * x.b j t) ∧
      (∑ s, a.sqr_sum s i) = ∑ t, (x.a i t)^2 := by
  intro a b
  refine ⟨rfl,segments x.kSplit ok.2.1 ok.2.2 (fun k => x.a i k * x.b j k),
    by
      rw [← segments x.kSplit ok.2.1 ok.2.2 (fun k => (x.a i k)^2)]
      apply sum_congr rfl
      intro s _
      change (∑ k : Fin (x.kSplit.len s), (((x.kSplit.get x.a.transpose s).transpose)^2) i k) = _
      simp only [Pi.pow_apply]
      rfl⟩

-- Any bijection from a flat product schedule to the batch/K axes
-- preserves the exact update, including the old destination once.
set_option maxHeartbeats 1500000 in
theorem batched {T : ℕ} (order : Fin T ≃ Fin S × Fin K)
    (x : sm90_bmn_bnk_mn_gemm_impl_In ℝ S M N K) (old : Tensor ℝ [M,N])
    (i : Fin M) (j : Fin N) :
    let a := (sm90_bmn_bnk_mn_gemm_impl_spec S M N K).f_machine old x
    let b := (sm100_bmn_bnk_mn_gemm_impl_spec S M N K).f_machine old ⟨x.a,x.b⟩
    a = b ∧ a i j = old i j + ∑ t, x.a (order t).1 i (order t).2 *
      x.b (order t).1 j (order t).2 := by
  intro a b
  refine ⟨rfl,?_⟩
  let term := fun z : Fin S × Fin K => x.a z.1 i z.2 * x.b z.1 j z.2
  rw [Equiv.sum_comp order term,Fintype.sum_prod_type]
  change old i j + (∑ s, Tensor.matmul (x.a s) (Tensor.transpose (x.b s))) i j = _
  rw [Finset.sum_apply,Finset.sum_apply]
  rfl

end Hcu.Split
#print axioms Hcu.Split.batched
#print axioms Hcu.Split.prenorm
