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

-- The ISA projection supplies the product pairs, not a pre-summed partial.
-- The equivalence describes the layout of the loads over the head dimension.
theorem fromLoads {B H D width row : ℕ} {len : Fin B → ℕ}
    (a : flash_bwd_dot_do_o_kernel_In ℝ B H D len)
    (state : (b : Fin B) → Tensor ℝ [len b,H,D])
    (b : Fin B) (i : Fin (len b)) (h : Fin H)
    (addr : Fin 8 × Fin width ≃ Fin D)
    (terms : List (ℕ × ℕ)) (checked : Valid (width,row,terms))
    (left right : Fin 8 → ℕ → ℝ)
    (loads : ∀ (l : Fin 8) (k : Fin width), left l (row*width+k.val) = a.dout b i h (addr (l,k)) ∧
      right l ((row+4)*width+k.val) = a.o b i h (addr (l,k)))
    (clear : Bool) (scale : ℝ) (unit : scale = 1) :
    let acc := fun l => (terms.map fun p => left l p.1 * right l p.2).sum
    scale * exchange 1 (exchange 2 (exchange 4 acc)) 0 =
      ((flash_bwd_dot_do_o_kernel_spec B H D len clear).f_math state a).dsoftmax_sum b h i := by
  intro acc
  let value := fun d => a.dout b i h d * a.o b i h d
  have localSum (l : Fin 8) : acc l = ∑ k : Fin width, value (addr (l,k)) := by
    let f := fun k => left l (row*width+k) * right l ((row+4)*width+k)
    have rows : (∑ k : Fin width, f k.val) = ∑ k : Fin width, value (addr (l,k)) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold value f
      rw [(loads l k).1,(loads l k).2]
    rw [← rows, Fin.sum_univ_eq_sum_range f]
    have order : terms.Perm (expected width row) := checked.2.2
    unfold acc
    rw [(order.map (fun p => left l p.1 * right l p.2)).sum_eq,expected,List.map_map]
    change ((List.range width).map f).sum = _
    suffices ∀ n : ℕ, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k from this width
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,Finset.sum_range_succ]; simp [ih]
  rw [unit,one_mul,sum8]
  simp_rw [localSum]
  change _ = ∑ d : Fin D, value d
  rw [← Fintype.sum_prod_type' (fun l k => value (addr (l,k)))]
  exact Fintype.sum_equiv addr _ value (by intro _; rfl)

#print axioms Hcu.Butterfly.fromLoads
#print axioms Hcu.Butterfly.dot
end Hcu.Butterfly
