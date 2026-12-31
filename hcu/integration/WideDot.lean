noncomputable section
namespace Hcu.Attention.Wide
open Hcu.Butterfly Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

def column : Fin 8 × Fin 16 ≃ Fin 128 where
  toFun p := ⟨64*(p.2.val/8)+8*p.1.val+p.2.val%8,by omega⟩
  invFun d := (⟨d.val%64/8,by omega⟩,⟨8*(d.val/64)+d.val%8,by omega⟩)
  left_inv p := by
    ext <;> simp only <;> omega
  right_inv d := by ext; simp only; omega

def Value (c : Array Delta.Inst) (ps : Delta.Pairs) :=
  ∀ (a : flash_bwd_dot_do_o_kernel_In ℝ 1 2 128 (fun _ => 129))
    (state : (b : Fin 1) → Tensor ℝ [129,2,128]) (r : Fin 129) (h : Fin 2) (clear : Bool),
  let terms := ps (stripe r)
  let partials := fun l : Fin 8 => (terms.map fun p =>
    a.dout 0 r h (column (l,⟨p.1%16,by omega⟩)) *
    a.o 0 r h (column (l,⟨p.2%16,by omega⟩))).sum
  Written c h r ∧
  (∀ d : Fin 128, ∃ log u,
    (run c h (r.val/128) (owner r+d.val%64/8)).toOption = some log ∧
    (loadPC (2*stripe r+d.val/64),0,u) ∈ log ∧
    (loadPC (2*stripe r+d.val/64+8),1,u) ∈ log ∧
    u+2*(d.val%8) = 512*r.val+256*h.val+2*d.val ∧ u+16 ≤ 66048) ∧
  exchange 1 (exchange 2 (exchange 4 partials)) 0 =
    ((flash_bwd_dot_do_o_kernel_spec 1 2 128 (fun _ => 129) clear).f_math state a).dsoftmax_sum 0 h r

theorem value {c ps} (ok : Checked c ps) : Value c ps := by
  intro a state r h clear terms partials
  refine ⟨ok.2.2.1 _ _ h.isLt (by omega), fun d => pairAt ok.1 h.isLt r.isLt d.isLt,?_⟩
  let left := fun (l : Fin 8) (p : Nat) => a.dout 0 r h (column (l,⟨p%16,by omega⟩))
  let right := fun (l : Fin 8) (p : Nat) => a.o 0 r h (column (l,⟨p%16,by omega⟩))
  have loads (l : Fin 8) (k : Fin 16) :
      left l (stripe r*16+k.val) = a.dout 0 r h (column (l,k)) ∧
      right l ((stripe r+4)*16+k.val) = a.o 0 r h (column (l,k)) := by
    unfold left right
    have eq (n : Nat) : (⟨(n*16+k.val)%16,by omega⟩ : Fin 16) = k := by
      apply Fin.ext
      simp only
      omega
    rw [eq,eq]
    exact ⟨rfl,rfl⟩
  have eq := fromLoads a state 0 r h column terms (ok.2.1 (stripe r) (by unfold stripe; omega))
    left right loads clear 1 rfl
  simpa only [one_mul] using eq

#print axioms Hcu.Attention.Wide.value
end Hcu.Attention.Wide
end
