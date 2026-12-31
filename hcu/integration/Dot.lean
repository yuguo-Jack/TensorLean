import Hcu.Check.Butterfly
import Hcu.Check.Delta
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

end

noncomputable section
namespace Hcu.Attention.Delta
open Hcu.Butterfly Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

-- Fin 8 is the local lane within a row, then the slot within one load.
def column : Fin 8 × Fin 8 ≃ Fin 64 where
  toFun p := ⟨8*p.1.val+p.2.val,by omega⟩
  invFun d := (⟨d.val/8,by omega⟩,⟨d.val%8,by omega⟩)
  left_inv p := by
    ext <;> simp
    omega
  right_inv d := by ext; simp; omega

def Value (c : Array Inst) (ps : Pairs) :=
  ∀ (a : flash_bwd_dot_do_o_kernel_In ℝ 1 2 64 (fun _ => 128))
    (state : (b : Fin 1) → Tensor ℝ [128,2,64]) (r : Fin 128) (h : Fin 2) (clear : Bool),
  let terms := ps (r.val/32)
  let partials := fun l : Fin 8 => (terms.map fun p =>
    a.dout 0 r h (column (l,⟨p.1%8,by omega⟩)) *
    a.o 0 r h (column (l,⟨p.2%8,by omega⟩))).sum
  Written c h r ∧
  (∀ d : Fin 64, ∃ log u,
    (walk c h (owner r+d.val/8)).toOption = some log ∧
    (loadPC (r.val/32),0,u) ∈ log ∧ (loadPC (r.val/32+4),1,u) ∈ log ∧
    u+2*(d.val%8) = 256*r.val+128*h.val+2*d.val ∧ u+16 ≤ 32768) ∧
  exchange 1 (exchange 2 (exchange 4 partials)) 0 =
    ((flash_bwd_dot_do_o_kernel_spec 1 2 64 (fun _ => 128) clear).f_math state a).dsoftmax_sum 0 h r

theorem value {c ps} (ok : Checked c ps) : Value c ps := by
  intro a state r h clear terms partials
  refine ⟨writer ok.1 h.isLt r.isLt,?_,?_⟩
  · intro d
    obtain ⟨log,u,_,hs⟩ := pairAt ok.1 h.isLt r.isLt d.isLt
    exact ⟨log,u,hs⟩
  let left := fun (l : Fin 8) (p : Nat) => a.dout 0 r h (column (l,⟨p%8,by omega⟩))
  let right := fun (l : Fin 8) (p : Nat) => a.o 0 r h (column (l,⟨p%8,by omega⟩))
  have loads (l k : Fin 8) :
      left l (r.val/32*8+k.val) = a.dout 0 r h (column (l,k)) ∧
      right l ((r.val/32+4)*8+k.val) = a.o 0 r h (column (l,k)) := by
    unfold left right
    have eq (n : Nat) : (⟨(n*8+k.val)%8,by omega⟩ : Fin 8) = k := by
      apply Fin.ext
      simp only
      omega
    rw [eq,eq]
    exact ⟨rfl,rfl⟩
  have eq := fromLoads a state 0 r h column terms (ok.2 (r.val/32) (by omega))
    left right loads clear 1 rfl
  simpa only [one_mul] using eq

#print axioms Hcu.Attention.Delta.value
end Hcu.Attention.Delta
end
