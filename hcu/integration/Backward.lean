import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
import CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
import CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel
import CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess
import CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess

/-! Reuse the FA2 row contract on FA3 padded and FA4 ragged tensors.
    Compare the three dQ epilogues at the same logical coordinate.
    No assumption that their physical strides or actual ISA agree. -/
noncomputable section
namespace Hcu.Backward
open Spec
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
open CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
open CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess

variable {B H D V N L R S : ℕ} {q : Fin B → ℕ}

def row2 (a : flash_bwd_dot_do_o_kernel_In ℝ B H V q) :=
  ((flash_bwd_dot_do_o_kernel_spec B H V q a.Clear_dQaccum).f_math 0 a).dsoftmax_sum

-- The R storage rows can exceed both the configured length L and a
-- particular problem's valid length. Padded rows must never index O.
set_option maxHeartbeats 1500000 in
theorem padded (a : FlashAttnBwdPreprocess_In ℝ B H V L)
    (s : FlashAttnBwdPreprocess_State ℝ B H D L R N)
    (b : Fin B) (h : Fin H) (i : Fin R) :
    let r := (FlashAttnBwdPreprocess_spec B H D V L R N).f_machine s a
    let src : flash_bwd_dot_do_o_kernel_In ℝ B H V (fun _ => L) :=
      ⟨a.o, a.dout, a.Clear_dQaccum⟩
    r.dq_accum = (if a.Clear_dQaccum then 0 else s.dq_accum) ∧
    r.dq_semaphore = s.dq_semaphore.map (fun _ => 0) ∧
    (∀ inside : i.val < a.seqlen_q b ∧ i.val < L,
      r.dsoftmax_sum b h i = row2 src b h ⟨i.val,inside.2⟩) ∧
    (a.seqlen_q b ≤ i.val ∨ L ≤ i.val →
      r.dsoftmax_sum b h i = 0 ∧ r.softmax_lse_log2 b h i = ⊤) := by
  intro r src
  refine ⟨rfl,rfl,?_,?_⟩
  · intro inside
    simp only [r,FlashAttnBwdPreprocess_spec]
    split
    · rfl
    · rename_i no
      exact (no inside).elim
  · intro outside
    have n : ¬ (i.val < a.seqlen_q b ∧ i.val < L) := fun h =>
      outside.elim (Nat.not_le.mpr h.1) (Nat.not_le.mpr h.2)
    simp only [r,FlashAttnBwdPreprocess_spec]
    constructor <;> split
    · rename_i yes
      exact (n yes).elim
    · rfl
    · rename_i yes
      exact (n yes).elim
    · rfl

-- Recover the same row if the optional dLSE is absent; if present,
-- subtract it once, after the lane reduction.
set_option maxHeartbeats 1500000 in
theorem ragged (a : FlashAttentionBackwardPreprocess_In ℝ B H V N q)
    (s : (b : Fin B) → Tensor ℝ [H,q b,D]) (b : Fin B) (h : Fin H) (i : Fin (q b)) :
    let spec := FlashAttentionBackwardPreprocess_spec B H D V N q
    let src : flash_bwd_dot_do_o_kernel_In ℝ B H V q := ⟨a.mO,a.mdO,a.clearDqAccum⟩
    spec.f_machine s a = (if a.clearDqAccum then 0 else s) ∧
    (spec.f_math s a).mPdPsum b h i + (a.mdLSE.map (· b h i)).getD 0 =
      row2 src b h i := by
  intro spec src
  refine ⟨rfl,?_⟩
  change row2 src b h i - _ + _ = _
  exact sub_add_cancel _ _

-- Any permutation of the split axis, then transpose row/head and scale.
-- This is an exact real-valued statement. It cannot authorize reordering
-- floating-point additions in a numerical certificate.
set_option maxHeartbeats 1500000 in
theorem post (a : flash_bwd_convert_dq_kernel_In ℝ S B H D q)
    (s : FlashAttnBwdPostprocessConvertdQ_State ℝ B H D q)
    (L R : ℕ) (order : Fin S ≃ Fin S)
    (b : Fin B) (i : Fin (q b)) (h : Fin H) (d : Fin D) :
    let merged : (b : Fin B) → Tensor ℝ [H,q b,D] :=
      fun b h i d => ∑ t, a.dq_accum (order t) b i h d
    let c := a.scale_softmax_rp_dropout
    let dq := ((flash_bwd_convert_dq_kernel_spec S B H D q).f_math () a).dq b i h d
    let r3 := (FlashAttnBwdPostprocessConvertdQ_spec B H L D q).f_machine s ⟨merged,c⟩
    let r4 := (FlashAttentionBackwardPostprocess_spec B H D R q).f_math () ⟨merged,c,none⟩
    r3.dq b i h d = dq ∧ r4.mdQ b i h d = dq ∧ r4.dsink = none := by
  intro merged c dq r3 r4
  have key : c * merged b h i d = dq := by
    change c * (∑ t, a.dq_accum (order t) b i h d) = c * (∑ t, a.dq_accum t b i h d)
    exact congrArg (c * ·) (Equiv.sum_comp order (fun t => a.dq_accum t b i h d))
  exact ⟨key,key,rfl⟩

-- Connect the actual FA2 split accumulation to its final conversion.
-- keySplit must cover the row: getOr otherwise returns each split itself.
set_option maxHeartbeats 4000000 in
theorem parallel {P G : ℕ} {k : Fin B → ℕ}
    (a : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B P G D L S q k)
    (covers : ∀ b, k b ≤ L)
    (nz : (if a.softcap = 0 then a.scale_softmax else a.softcap) ≠ 0)
    (b : Fin B) (h : Fin (P*G)) (d : Fin D) :
    let main := flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec B P G D L S q k
    let c := if a.softcap = 0 then a.scale_softmax else a.softcap
    let dq := (flash_bwd_convert_dq_kernel_spec S B (P*G) D q).f_math ()
      ⟨main.f_machine 0 a,c⟩
    let kv := main.f_math 0 a
    let key := Tensor.repeat_interleave (a.problem b).k G
    (∀ i, dq.dq b i h d = ∑ j, (a.PdS b).2.2 h i j * key h j d) ∧
    (∀ j, kv.dk b j h d = ∑ i, (a.PdS b).2.2 h i j * (a.problem b).q h i d) ∧
    (∀ j, kv.dv b j h d = ∑ i, (a.PdS b).2.1 h i j * a.dout b i h d) := by
  intro main c dq kv key
  refine ⟨?_,fun j => rfl,fun j => rfl⟩
  intro i
  let sel := fun (s : Fin S) (j : Fin (k b)) =>
    decide (Tensor.getOr a.keySplit j.val s = s)
  let ds := fun j => (a.PdS b).2.2 h i j
  change c * (∑ s : Fin S, ((0 : ℝ) +
    (∑ j, (if !(sel s j) then 0 else ds j) * key h j d) / c)) = _
  simp only [zero_add, ← Finset.sum_div]
  rw [mul_div_cancel₀ _ nz, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  have lt := Nat.lt_of_lt_of_le j.isLt (covers b)
  have selected (s : Fin S) : sel s j = decide (a.keySplit ⟨j.val,lt⟩ = s) := by
    unfold sel Tensor.getOr
    rw [dite_eq_left lt]
    rfl
  simp [selected, ds, ite_mul]

#print axioms Hcu.Backward.parallel

end Hcu.Backward
#print axioms Hcu.Backward.padded
#print axioms Hcu.Backward.ragged
#print axioms Hcu.Backward.post
