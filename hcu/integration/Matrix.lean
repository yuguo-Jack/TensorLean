import Hcu.Check.Axis
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

noncomputable section
namespace Hcu.Attention.Matrix
open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-- One dynamic use of a checked static chain, at a physical destination.
    Different iterations may instantiate the same chain with different inputs. -/
structure Piece where
  q : Chain
  checked : Contracts q
  x : Inputs ℝ
  rf : File ℝ
  l : Fin 64
  d : Fin 4

def Piece.value (p : Piece) :=
  (p.q.steps.foldl (issue p.x) p.rf) (terminal p.q.seed p.q.steps + p.d) p.l -
    p.rf (p.q.seed + p.d) p.l

abbrev Index := Piece × Step × ℕ

def entries (ps : List Piece) : List Index :=
  ps.flatMap fun p => p.q.steps.flatMap fun s => (List.range 16).map fun t => (p,s,t)

def left (i : Index) : ℝ :=
  let (p,s,t) := i
  p.x s.pc (s.a+t%4/2) (p.l.val%16 + 16*(t/4)) (t%2)

def right (i : Index) : ℝ :=
  let (p,s,t) := i
  p.x s.pc (s.b+t%4/2) (4*p.d.val+p.l.val/16 + 16*(t/4)) (t%2)

def total (ps : List Piece) := (ps.map Piece.value).sum

theorem fromRegisters (ps : List Piece) :
    total ps = ((entries ps).map (fun t => left t * right t)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := (p.checked.2.2 ℝ p.x p.rf p.l p.d p.l.isLt p.d.isLt).2
    unfold total at *
    rw [List.map_cons,List.sum_cons,Piece.value,h,add_sub_cancel_left,ih]
    simp only [entries,List.flatMap_cons,List.map_append,List.sum_append,List.map_flatMap,
      List.map_map]
    rfl

theorem oneStripe (p : Piece) (ok : valid p.q = true) (a b : ℕ → ℝ)
    (inputs : ∀ (i : ℕ) (s : Step), p.q.steps[i]? = some s →
      ∀ t < 16, left (p,s,t) = a (Axis.component p.q.transposed i t) ∧
        right (p,s,t) = b (Axis.component p.q.transposed i t)) :
    p.value = ∑ k ∈ Finset.range (16*p.q.depth), a k * b k := by
  have cases : p.q.depth = 4 ∨ p.q.depth = 8 ∧ p.q.transposed = false := by
    cases ht : p.q.transposed <;> simp [valid,ht] at ok <;> grind
  have size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have len : p.q.steps.length = p.q.depth := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp size).2
  let stepAt := fun i : Nat => p.q.steps[i]?.getD default
  have all : (List.range p.q.depth).map stepAt = p.q.steps := by
    apply List.ext_getElem (by simp [len])
    intro i _ hi
    simp [stepAt,List.getElem?_eq_getElem hi]
  let f := fun k => a k * b k
  have matchTerms : (p.q.steps.flatMap fun s => products p.x s p.l p.d) =
      (Axis.axes p.q.transposed p.q.depth).map f := by
    rw [← all,List.flatMap_map,Axis.axes,List.map_flatMap]
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    have lt : i < p.q.steps.length := by rw [len]; exact List.mem_range.mp hi
    have e : p.q.steps[i]? = some (stepAt i) := by simp [stepAt,List.getElem?_eq_getElem lt]
    rw [products,List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨x,y⟩ := inputs i _ e t (List.mem_range.mp ht)
    exact congrArg₂ (· * ·) x y
  have v := (p.checked.2.2 ℝ p.x p.rf p.l p.d p.l.isLt p.d.isLt).2
  unfold Piece.value
  rw [v,add_sub_cancel_left,matchTerms,((Axis.sweep _ _ cases).map f).sum_eq]
  generalize 16*p.q.depth = m
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ,Finset.sum_range_succ]; simp [ih,f]

variable {n : ℕ}

/-- A checkable obligation on the individual half operands. None denotes
    padding; actual contributions cover the logical dimension exactly once. -/
def Layout (ps : List Piece) (a b : Fin n → ℝ) : Prop :=
  ∃ index : Index → Option (Fin n),
    ((entries ps).filterMap index).Perm (List.ofFn fun i : Fin n => i) ∧
    ∀ u ∈ entries ps,
      match index u with
      | none => left u = 0 ∨ right u = 0
      | some t => left u = a t ∧ right u = b t

theorem dot (ps : List Piece) (a b : Fin n → ℝ) (h : Layout ps a b) :
    total ps = ∑ i, a i * b i := by
  obtain ⟨index,order,values⟩ := h
  rw [fromRegisters]
  let f := fun t => a t * b t
  suffices (∀ us : List Index, (∀ u ∈ us, u ∈ entries ps) →
      (us.map fun t => left t * right t).sum = ((us.filterMap index).map f).sum) by
    rw [this _ (fun _ m => m),(order.map f).sum_eq,List.map_ofFn,List.sum_ofFn]
    rfl
  intro us
  induction us with
  | nil => simp
  | cons u us ih =>
    intro inside
    have h := values u (inside u (by simp))
    have rest := ih (fun v m => inside v (by simp [m]))
    cases e : index u with
    | none =>
      rw [e] at h
      rcases h with z | z <;> simp [e,z,rest]
    | some t =>
      rw [e] at h
      simp [e,h.1,h.2,rest,f]

variable {B H G D L N : ℕ} {q k : Fin B → ℕ}
  (a : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B H G D L N q k)
  (b : Fin B) (h : Fin (H*G)) (i : Fin (q b)) (j : Fin (k b)) (d : Fin D)

theorem qk (ps : List Piece) (cap : (a.problem b).softcap = 0)
    (bias : (a.problem b).alibi_slopes = none)
    (layout : Layout ps ((a.problem b).q h i)
      (Tensor.repeat_interleave (a.problem b).k G h j)) :
    (a.problem b).scale_softmax * total ps = scores (a.problem b) h i j := by
  rw [dot _ _ _ layout]
  simp only [scores,cap,bias,ite_true]
  change _ = _ - (0 : ℝ)
  rw [sub_zero]
  rfl

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template

def weights (input : BatchAttn ℝ B H G D q k) (batch : Fin B) (head : Fin (H*G))
    (row : Fin (q batch)) : Tensor ℝ [k batch] :=
  let p := input.problem batch
  let z : Tensor (WithBot ℝ) [k batch] := fun col =>
    if !(visible p head row col) then ⊥ else ↑(scores p head row col)
  Tensor.softmax z

theorem pv (input : BatchAttn ℝ B H G D q k) (ps : List Piece)
    (layout : Layout ps (weights input b h i)
      (fun t => Tensor.repeat_interleave (input.problem b).v G h t d)) :
    total ps = ((flash_fwd_kernel_spec B H G D q k).f_math () input).o b i h d := by
  exact dot _ _ _ layout

theorem dP (ps : List Piece)
    (layout : Layout ps (a.dout b i h) (Tensor.repeat_interleave (a.problem b).v G h j)) :
    total ps = ∑ t : Fin D, a.dout b i h t * Tensor.repeat_interleave (a.problem b).v G h j t := by
  exact dot _ _ _ layout

theorem grads (pq pk pv : List Piece)
    (uq : Layout pq ((a.PdS b).2.2 h i) (fun t => Tensor.repeat_interleave (a.problem b).k G h t d))
    (uk : Layout pk (fun t => (a.PdS b).2.2 h t j) (fun t => (a.problem b).q h t d))
    (uv : Layout pv (fun t => (a.PdS b).2.1 h t j) (fun t => a.dout b t h d)) :
    let out := (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec B H G D L N q k).f_math 0 a
    total pq = (∑ t, (a.PdS b).2.2 h i t * Tensor.repeat_interleave (a.problem b).k G h t d) ∧
    total pk = out.dk b j h d ∧ total pv = out.dv b j h d := by
  exact ⟨dot _ _ _ uq,dot _ _ _ uk,dot _ _ _ uv⟩

end Hcu.Attention.Matrix
#print axioms Hcu.Attention.Matrix.fromRegisters
#print axioms Hcu.Attention.Matrix.dot
#print axioms Hcu.Attention.Matrix.oneStripe
#print axioms Hcu.Attention.Matrix.qk
#print axioms Hcu.Attention.Matrix.grads
#print axioms Hcu.Attention.Matrix.pv
#print axioms Hcu.Attention.Matrix.dP
