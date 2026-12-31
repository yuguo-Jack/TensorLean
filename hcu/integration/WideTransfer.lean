-- This file follows DotTree.lean in the combined proof. No premise
-- assumes the final dot, its error, or agreement of two input vectors.
noncomputable section
namespace Hcu.Attention.Wide
open Hcu.Butterfly Spec Finset
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

abbrev RowInput := flash_bwd_dot_do_o_kernel_In ℝ 1 2 128 (fun _ => 129)
abbrev HalfMemory := Nat → BitVec 16
abbrev Decoder := BitVec 16 → ℝ

def selected (p : Pack.Route) (regs : Pack.Regs) (j : Nat) :=
  if j%2 = 0 then regs p.left p.x else regs p.right p.y

-- Commit both halves at the physical writer, not at the expected
-- address of the consumer. The register file may differ by column.
def Source (c : Raw.Code) (bs : List WidePack.Group) (base : Nat) (mem : HalfMemory)
    (read : Decoder) (a : RowInput) (r : Fin 129) (h : Fin 2) (cost : Fin 128 → ℝ) :=
  ∀ (d : Fin 128) b p, bs = [b] → b.routes[d.val/8]? = some p →
    ∃ regs cv, Pack.Sem c regs cv p ∧
      (∀ half, half < 2 →
        mem (CausalTail.address base h (2-r.val/64) (Placement.owner (r.val%64) d)
          (d.val/8) half) = CausalTail.halfWord (regs p.store p.data) half) ∧
      |read (cv (selected p regs d)) - a.o 0 r h d| ≤ cost d

def packet (base : Nat) (mem : HalfMemory) (read : Decoder)
    (r : Fin 129) (h : Fin 2) (d : Fin 128) :=
  read (mem (base + (512*r.val + 256*h.val + 16*(d.val/8)) + 2*(d.val%8)))

def expense (a : RowInput) (r : Fin 129) (h : Fin 2) (cost : Fin 128 → ℝ)
    (b : Fold.RoundCost) :=
  (∑ d, |a.dout 0 r h d| * cost d) + Fold.roundCost b

def reference (a : RowInput) (r : Fin 129) (h : Fin 2) :=
  ((flash_bwd_dot_do_o_kernel_spec 1 2 128 (fun _ => 129) false).f_math 0 a).dsoftmax_sum 0 h r

def Transfer (c : Raw.Code) (bs : List WidePack.Group) (dot : Array Delta.Inst)
    (trees : DotTree.Trees) :=
  ∀ base mem read a r h cost (x : Fold.Reduction) (b : Fold.RoundCost),
    base + 66048 ≤ 2^64 → Source c bs base mem read a r h cost →
    let o := packet base mem read r h
    let f : Fin 8 → DotTree.Term := fun l p =>
      a.dout 0 r h (column (l,⟨p.1%16,by omega⟩)) * o (column (l,⟨p.2%16,by omega⟩))
    DotTree.Computed (trees (stripe r)) f x b →
    Written dot h r ∧
    (∀ d : Fin 128, ∃ log,
      (run dot h (r.val/128) (owner r + d.val%64/8)).toOption = some log ∧
      (loadPC (2*stripe r + d.val/64+8),1,512*r.val + 256*h.val + 16*(d.val/8)) ∈ log ∧
      |o d - a.o 0 r h d| ≤ cost d) ∧
    |x.x1 0 - reference a r h| ≤ expense a r h cost b ∧
    ∀ (p p' v v' raw ep ev el : ℝ), |p'-p| ≤ ep → |v'-v| ≤ ev →
      |raw-p'*(v'-x.x1 0)| ≤ el →
      |raw-p*(v-reference a r h)| ≤
        Fold.jacCost p (v'-x.x1 0) ep ev (expense a r h cost b) el

set_option maxHeartbeats 3000000 in
theorem transfer {c bs dot trees} (link : CausalTail.Handoff c bs dot)
    (fit : DotTree.WideFit dot trees) : Transfer c bs dot trees := by
  intro base mem read a r h cost x b range src o f computed
  have each (d : Fin 128) : ∃ log,
      (run dot h (r.val/128) (owner r + d.val%64/8)).toOption = some log ∧
      (loadPC (2*stripe r + d.val/64+8),1,512*r.val + 256*h.val + 16*(d.val/8)) ∈ log ∧
      |o d - a.o 0 r h d| ≤ cost d := by
    obtain ⟨g,p,log,u,group,route,act,tr,_,loaded,_,addr,_,hand⟩ :=
      link base h r d range h.isLt r.isLt d.isLt
    obtain ⟨regs,cv,sem,commit,err⟩ := src d g p group route
    have eq := (CausalTail.ownership (base:=base) h.isLt r.isLt d.isLt).mpr
      ⟨rfl,rfl,rfl,rfl,rfl⟩
    have phys := eq.2.symm.trans addr
    unfold CausalTail.target at phys
    have off : u = 512*r.val + 256*h.val + 16*(d.val/8) := by omega
    subst u
    refine ⟨log,tr,loaded,?_⟩
    unfold o packet
    rw [hand regs cv mem sem commit]
    unfold selected at err
    split <;> rename_i test <;> simpa [test] using err
  let input : RowInput := ⟨(fun _ _ _ => o),a.dout,false⟩
  obtain ⟨w,rounded⟩ := fit input r h x b computed
  change |x.x1 0 - ∑ d, a.dout 0 r h d * o d| ≤ Fold.roundCost b at rounded
  have moved : |(∑ d, a.dout 0 r h d * o d) - reference a r h| ≤
      ∑ d, |a.dout 0 r h d| * cost d := by
    change |(∑ d, a.dout 0 r h d * o d) - ∑ d, a.dout 0 r h d * a.o 0 r h d| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [← mul_sub,abs_mul]
    obtain ⟨_,_,_,err⟩ := each d
    exact mul_le_mul_of_nonneg_left err (abs_nonneg _)
  have finalErr : |x.x1 0 - reference a r h| ≤ expense a r h cost b :=
    (Fold.propagate _ _ _ _ moved).trans (add_le_add le_rfl rounded)
  exact ⟨w,each,finalErr,fun _ _ _ _ _ _ _ _ hp hv hl => Fold.jacobian hp hv finalErr hl⟩

#print axioms Hcu.Attention.Wide.transfer
end Hcu.Attention.Wide
end
