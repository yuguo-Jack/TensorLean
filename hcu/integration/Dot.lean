import Hcu.Check.Butterfly
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

noncomputable section
namespace Hcu.Butterfly
open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

def exchange (m : ℕ) (x : Fin 8 → ℝ) (lane : Fin 8) :=
  x lane + x ⟨(lane.val ^^^ m) % 8, Nat.mod_lt _ (by decide)⟩

theorem sum8 (x : Fin 8 → ℝ) :
    exchange 1 (exchange 2 (exchange 4 x)) 0 = ∑ i, x i := by
  change x 0 + x 4 + (x 2 + x 6) + (x 1 + x 5 + (x 3 + x 7)) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num
  ring

-- The group of lanes can own any partition of a row. The actual partition,
-- row addressing, full EXEC at shuffle and s33 = 1 remain obligations.
theorem dot {B H D : ℕ} {len : Fin B → ℕ}
    (a : flash_bwd_dot_do_o_kernel_In ℝ B H D len)
    (state : (b : Fin B) → Tensor ℝ [len b,H,D])
    (b : Fin B) (i : Fin (len b)) (h : Fin H) (owner : Fin D → Fin 8)
    (x : Fin 8 → ℝ) (parts : ∀ l, x l =
      ∑ d : Fin D, if owner d = l then a.dout b i h d * a.o b i h d else 0)
    (clear : Bool) (scale : ℝ) (unit : scale = 1) :
    scale * exchange 1 (exchange 2 (exchange 4 x)) 0 =
      ((flash_bwd_dot_do_o_kernel_spec B H D len clear).f_math state a).dsoftmax_sum b h i := by
  rw [unit,one_mul,sum8]
  simp_rw [parts]
  rw [Finset.sum_comm]
  change _ = ∑ d : Fin D, a.dout b i h d * a.o b i h d
  simp

#print axioms Hcu.Butterfly.dot
end Hcu.Butterfly
