import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
import CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
import CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine
-- Insert the checked Attention.lean definitions after imports when elaborating.

namespace Hcu.Attention
open Spec
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
open CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine
variable {B H D : ℕ} {q splits : Fin B → ℕ}

-- FA3 is a state update. A single split leaves the previous output alone.
set_option maxHeartbeats 1200000 in
theorem combine3 (state : FlashAttnFwdCombine_State ℝ B H D q)
    (input : FlashAttnFwdCombine_In ℝ B H D q splits)
    (b : Fin B) (i : Fin (q b)) (h : Fin H) (d : Fin D)
    (xs : List (Finset (Fin (splits b)) × ℝ)) (all : Tiling xs Finset.univ) :
    let z := fun s => input.softmax_lseaccum b s h i
    let v := fun s => input.oaccum b s h i d
    let result := (FlashAttnFwdCombine_spec B H D q splits).f_machine state input
    result.o b i h d = if 1 < splits b then
      (if (Finset.univ.filter fun s => z s ≠ ⊥).Nonempty then
        (online z v xs).num / (online z v xs).den else 0)
      else state.o b i h d := by
  intro z v result
  rw [equivalent z v xs all]
  rfl

-- FA4 uses different input strides and has no previous output.
set_option maxHeartbeats 1200000 in
theorem combine4 (input : FlashAttentionForwardCombine_In ℝ B H D q splits)
    (b : Fin B) (i : Fin (q b)) (h : Fin H) (d : Fin D)
    (xs : List (Finset (Fin (splits b)) × ℝ)) (all : Tiling xs Finset.univ) :
    let z := fun s => input.mLSE_partial b s h i
    let v := fun s => input.mO_partial b s i h d
    let result := (FlashAttentionForwardCombine_spec B H D q splits).f_math () input
    result.mO b i h d = (online z v xs).num / (online z v xs).den := by
  intro z v result
  exact (equivalent z v xs all).symm


set_option maxHeartbeats 1200000 in
theorem lse3 (state : FlashAttnFwdCombine_State ℝ B H D q)
    (input : FlashAttnFwdCombine_In ℝ B H D q splits)
    (b : Fin B) (i : Fin (q b)) (h : Fin H)
    (xs : List (Finset (Fin (splits b)) × ℝ)) (all : Tiling xs Finset.univ) :
    let z := fun s => input.softmax_lseaccum b s h i
    let result := (FlashAttnFwdCombine_spec B H D q splits).f_machine state input
    result.softmax_lse b h i =
      if 1 < splits b then finishLSE (online z (fun _ => 0) xs)
      else state.softmax_lse b h i := by
  intro z result
  rw [lse z (fun _ => 0) xs all]
  rfl

set_option maxHeartbeats 1200000 in
theorem lse4 (input : FlashAttentionForwardCombine_In ℝ B H D q splits)
    (b : Fin B) (i : Fin (q b)) (h : Fin H)
    (xs : List (Finset (Fin (splits b)) × ℝ)) (all : Tiling xs Finset.univ) :
    let z := fun s => input.mLSE_partial b s h i
    let result := (FlashAttentionForwardCombine_spec B H D q splits).f_math () input
    result.mLSE b h i = finishLSE (online z (fun _ => 0) xs) := by
  intro z result
  rw [lse z (fun _ => 0) xs all]
  rfl

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template

-- The split count can be zero. The combine kernel returns bottom on empty input.
set_option maxHeartbeats 1500000 in
theorem combine2 {N L : ℕ} (input : flash_fwd_splitkv_combine_kernel_In ℝ N B H D L)
    (b : Fin B) (i : Fin L) (h : Fin H) (d : Fin D)
    (xs : List (Finset (Fin N) × ℝ)) (all : Tiling xs Finset.univ) :
    let z := fun s => input.softmax_lseaccum s b h i
    let v := fun s => input.oaccum s b h i d
    let result := (flash_fwd_splitkv_combine_kernel_spec N B H D L).f_math () input
    result.o b i h d = (online z v xs).num / (online z v xs).den ∧
      result.softmax_lse b h i = finishLSE (online z v xs) := by
  intro z v result
  constructor
  · exact (equivalent z v xs all).symm
  · rw [lse z v xs all]
    rfl

-- FA2 forward stores top, in contrast to the combine kernel's bottom.
-- A proof for arbitrary scores alone would miss this part of the ABI.
set_option maxHeartbeats 2000000 in
theorem forward2 {Hk G : ℕ} {k : Fin B → ℕ} (input : BatchAttn ℝ B Hk G D q k)
    (b : Fin B) (i : Fin (q b)) (h : Fin (Hk * G)) (d : Fin D)
    (xs : List (Finset (Fin (k b)) × ℝ)) (all : Tiling xs Finset.univ) :
    let p := input.problem b
    let sees := visible p
    let z : Tensor (WithBot ℝ) [k b] := fun j =>
      if !(sees h i j) then ⊥ else ↑(scores p h i j)
    let v := fun j => Tensor.repeat_interleave p.v G h j d
    let result := (flash_fwd_kernel_spec B Hk G D q k).f_math () input
    let keys := Finset.univ.filter fun j => sees h i j = true
    result.o b i h d = (online z v xs).num / (online z v xs).den ∧
      result.softmax_lse b h i = if keys.Nonempty then
        ↑(WithBot.unbotD 0 (finishLSE (online z v xs))) else ⊤ := by
  intro p sees z v result keys
  constructor
  · exact (equivalent z v xs all).symm
  · rw [lse z v xs all]
    rfl

-- Each key belongs to exactly one split. Empty splits and splits made up
-- entirely of masked keys are allowed, including when the whole row is empty.
section Split
open Finset
variable {n N : ℕ}

def logMass (d : ℝ) : WithBot ℝ :=
  if d = 0 then ⊥ else ↑(Real.log d)

theorem logMass_eq (z : Tensor (WithBot ℝ) [n]) :
    logMass (∑ j, weight (z j)) = (Tensor.logsumexp z : Tensor (WithBot ℝ) []) := by
  let keep := univ.filter (fun j => z j ≠ ⊥)
  have e : (∑ j, weight (z j)) = ∑ i ∈ keep, Real.exp (WithBot.unbotD 0 (z i)) := by
    unfold keep
    rw [sum_filter]
    exact sum_congr rfl (by intro i _; unfold weight; split <;> simp_all)
  change _ = if keep.Nonempty then
    (↑(Real.log (∑ i ∈ keep, Real.exp (WithBot.unbotD 0 (z i)))) : WithBot ℝ) else ⊥
  rw [e]
  by_cases h : keep.Nonempty
  · have pos := sum_pos (fun i (_ : i ∈ keep) => Real.exp_pos (WithBot.unbotD 0 (z i))) h
    simp [logMass, h, pos.ne']
  · simp [logMass, not_nonempty_iff_eq_empty.mp h]

theorem splitRestore (z : Tensor (WithBot ℝ) [n]) (v : Fin n → ℝ)
    (owner : Fin n → Fin N) :
    let part := fun s => univ.filter fun i => owner i = s
    let den := fun s => ∑ i ∈ part s, weight (z i)
    let num := fun s => ∑ i ∈ part s, weight (z i) * v i
    let L : Tensor (WithBot ℝ) [N] := fun s => logMass (den s)
    (∑ s, (Tensor.softmax L : Tensor ℝ [N]) s * (num s / den s)) =
        (∑ i, (Tensor.softmax z : Tensor ℝ [n]) i * v i) ∧
      (Tensor.logsumexp L : Tensor (WithBot ℝ) []) = Tensor.logsumexp z := by
  intro part den num L
  have nn (i : Fin n) : 0 ≤ weight (z i) := by
    unfold weight
    split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have mass (s : Fin N) : weight (L s) = den s := by
    have bound : 0 ≤ den s := sum_nonneg (fun i _ => nn i)
    by_cases h : den s = 0
    · simp [L, logMass, h, weight]
    · simp [L, logMass, h, weight, Real.exp_log (lt_of_le_of_ne bound (Ne.symm h))]
  have total : (∑ s, weight (L s)) = ∑ i, weight (z i) := by
    simp_rw [mass]
    exact sum_fiberwise _ owner _
  have prod (s : Fin N) : weight (L s) * (num s / den s) = num s := by
    rw [mass]
    by_cases h : den s = 0
    · have hz := (sum_eq_zero_iff_of_nonneg (s := part s)
        (f := fun i => weight (z i)) (fun i _ => nn i)).mp h
      rw [h, zero_mul]
      exact (sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]).symm
    · exact mul_div_cancel₀ _ h
  have sumprod : (∑ s, weight (L s) * (num s / den s)) = ∑ i, weight (z i) * v i := by
    simp_rw [prod]
    exact sum_fiberwise _ owner _
  constructor
  · rw [upstream L (fun s => num s / den s), upstream z v, sumprod, total]
  · rw [← logMass_eq L, ← logMass_eq z, total]

end Split

end Hcu.Attention
#print axioms Hcu.Attention.lse3
#print axioms Hcu.Attention.lse4
#print axioms Hcu.Attention.combine3
#print axioms Hcu.Attention.combine4
#print axioms Hcu.Attention.forward2
#print axioms Hcu.Attention.combine2
#print axioms Hcu.Attention.splitRestore
