import Hcu.Check.Flow
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Hcu.Attention
open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

def idealOps : Ops ℝ where
  fma := fun a b c => a*b+c
  exp2 := fun z => Real.exp (Real.log 2*z)
  sub := (·-·)
  mul := (·*·)
  convert := id

variable {B H G D L N : ℕ} {q k : Fin B → ℕ}
  (a : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B H G D L N q k)
  (b : Fin B) (h : Fin (H*G)) (i : Fin (q b)) (j : Fin (k b))

def dvDot := ∑ t : Fin D, a.dout b i h t * Tensor.repeat_interleave (a.problem b).v G h j t

-- The normalized exponent is live-in dependent. A masked element is
-- handled by a separate zero path, not by exponentiating a finite sentinel.
set_option maxHeartbeats 1800000 in
theorem pdS (s : Flow) (ok : s.ok = true) (rf : ℕ → ℕ → ℝ)
    (keep : visible (a.problem b) h i j = true)
    (affine : Real.log 2*(rf s.affine s.score * rf s.affine s.gain + rf s.affine s.bias) =
      scores (a.problem b) h i j - a.softmax_lse b h i)
    (operands : s.mul ≠ 0 → rf s.sub s.dp = dvDot a b h i j ∧
      rf s.sub s.delta = a.dsoftmax_sum b h i) :
    (s.mul = 0 → replay idealOps rf s = (a.PdS b).2.1 h i j) ∧
    (s.mul ≠ 0 → replay idealOps rf s * dscores (a.problem b) h i j =
      (a.PdS b).2.2 h i j) := by
  let prob := Real.exp (scores (a.problem b) h i j - a.softmax_lse b h i)
  have p : (a.PdS b).2.1 h i j = prob := by
    change (if (!visible (a.problem b) h i j) then 0 else prob) = _
    simp [keep]
  have ds : (a.PdS b).2.2 h i j =
      prob * (dvDot a b h i j - a.dsoftmax_sum b h i) * dscores (a.problem b) h i j := by
    rw [← p]
    rfl
  rw [realization ok,p,ds]
  constructor
  · intro w
    simp [formula,idealOps,w,affine,prob]
  · intro w
    obtain ⟨u,v⟩ := operands w
    simp [formula,idealOps,w,affine,prob,u,v,mul_comm (dvDot a b h i j - a.dsoftmax_sum b h i)]

theorem maskedPdS (masked : visible (a.problem b) h i j = false) :
    (a.PdS b).2.1 h i j = 0 ∧ (a.PdS b).2.2 h i j = 0 := by
  have p : (a.PdS b).2.1 h i j = 0 := by
    change (if (!visible (a.problem b) h i j) then 0 else
      Real.exp (scores (a.problem b) h i j - a.softmax_lse b h i)) = 0
    simp [masked]
  refine ⟨p,?_⟩
  change (a.PdS b).2.1 h i j * (dvDot a b h i j - a.dsoftmax_sum b h i) *
    dscores (a.problem b) h i j = 0
  rw [p,zero_mul,zero_mul]

end Hcu.Attention
#print axioms Hcu.Attention.maskedPdS
#print axioms Hcu.Attention.pdS
