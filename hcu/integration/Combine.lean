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

end Hcu.Attention
#print axioms Hcu.Attention.combine3
#print axioms Hcu.Attention.combine4
