import Hcu.Check.MaskedMemory
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

noncomputable section
namespace Hcu.Masked.NV
open Spec Grid
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

variable (s : Grid.Shape) (x : Inputs)

def input : MGroupedMaskedIn ℝ s.m (256*s.panels) (128*s.depth) 2 where
  a := fun e i k => x.a e i k
  b := fun e j k => x.b e j k
  masked_m := fun e => valid s e
  block_m := 64

def prior : Tensor ℝ [2,s.m,256*s.panels] := fun e i j => x.old e i j

def nv90 := (sm90_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedMasked s.m (256*s.panels)
    (128*s.depth) 2 (fun _ => 0) false).f_machine (prior s x) (input s x)

def nv100 := (sm100_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedMasked s.m (256*s.panels)
    (128*s.depth) 2 (fun _ => 0) false).f_machine (prior s x) ⟨input s x,.identity⟩

def ideal (e i j : Nat) : ℝ := (((List.range (128*s.depth)).map (term x e i j)).sum : Int)

private theorem castSum (f : ℕ → Int) (m : ℕ) :
    (∑ k : Fin m, (f k : ℝ)) = (((List.range m).map f).sum : Int) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (f k : ℝ))]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,List.range_succ]; simp

variable (e : Fin 2) (i : Fin s.m) (j : Fin (256*s.panels))

def value := if i.val/64*64 < valid s e then ideal s x e i j else (x.old e i j : ℝ)

theorem upstream :
    nv90 s x e i j = value s x e i j ∧ nv100 s x e i j = value s x e i j := by
  have dot : (∑ k : Fin (128*s.depth), (x.a e i k : ℝ)*(x.b e j k : ℝ)) =
      ideal s x e i j := by
    simpa only [term,Int.cast_mul,ideal] using castSum (term x e i j) (128*s.depth)
  let product := ∑ k : Fin (128*s.depth), (x.a e i k : ℝ)*(x.b e j k : ℝ)
  change (if decide (i.val/64*64 < valid s e) then product else (x.old e i j : ℝ)) = _ ∧
    (if decide (i.val/64*64 < valid s e) then 1*product else (x.old e i j : ℝ)) = _
  simp only [product,one_mul,dot,value,decide_eq_true_eq,and_self]

-- The exact condition for agreement. The HCU zeroes the scheduled tail;
-- the upstream mathematical model computes a dot even on those rows.
theorem comparison {ts : List Grid.Tile} (ok : Memory.Safe s ts) :
    ((Grid.run s ts x e i j : ℝ) = nv90 s x e i j ∧
     (Grid.run s ts x e i j : ℝ) = nv100 s x e i j) ↔
    (valid s e ≤ i.val → i.val/64*64 < valid s e → ideal s x e i j = 0) := by
  have h := Grid.correct ok.1.1 x e i j e.isLt i.isLt j.isLt
  obtain ⟨a,b⟩ := upstream s x e i j
  rw [h,a,b,and_self]
  unfold Grid.reference classify value
  have hi := i.isLt
  by_cases tail : i.val/64*64 < valid s e
  · rw [ite_eq_left tail, ite_eq_right (by omega :
        ¬ (i.val ≥ s.m ∨ i.val/64 ≥ (valid s e + 63)/64))]
    by_cases active : i.val < valid s e
    · simp [active,ideal,not_le.mpr active]
    · simp [active,tail,le_of_not_gt active,eq_comm]
  · rw [ite_eq_right tail, ite_eq_left (by omega :
        i.val ≥ s.m ∨ i.val/64 ≥ (valid s e + 63)/64)]
    simp [tail]

-- Case 1 of examples/masked/run.cpp, zero-based expert 0 row 1 col 0.
-- The CPU input generator fills both experts' A, then B in j,k order.
-- Only the two vectors relevant to this point enter the witness.
private def sample : Grid.Shape := ⟨65,1,1,1,65,128⟩
private def jobs : List Grid.Tile := [(0,0,0,0,0),(1,0,0,1,0),(1,1,0,2,0)]
private def rowA : List Int := [3, -2, -2, 3, 1, 2, -3, -2, -3, 1, -3, 2, -2, -2, -2, 0, 1, -1, -2, 0, -2, -2, -2, 2, -3, -3, 3, -1, -2, -2, -3, -1, 3, 2, 1, -1, 0, -3, -1, 0, 1, 3, -1, 2, 2, -1, -1, 0, -3, 1, -1, 0, -1, -2, -1, -2, -2, -2, -3, 1, 3, -1, 1, 3, -2, 2, -3, -3, -2, 0, 2, -1, 2, -3, -2, 1, -1, 3, 3, 3, 3, 2, 3, 3, 3, -2, 2, 2, -3, -1, 0, 2, 0, 3, -2, 2, 1, 0, -2, -2, 1, 0, 2, 2, 1, 3, 0, 0, 2, 2, -3, 1, 1, 2, -1, -3, -1, 2, -1, 1, 2, 2, 1, -2, 2, 3, 1, -2]
private def colB : List Int := [1, 3, 0, -2, 3, -3, 1, 2, 0, -3, 0, 3, 3, 3, -1, -2, -2, 2, 2, -1, -2, 0, 2, -3, 3, -3, -3, 3, 3, -3, 0, -3, 3, 2, 3, -3, 2, 3, 3, 2, 0, -2, -3, -2, 2, 1, -2, -3, 1, -2, -1, -2, 0, 0, 0, 2, -3, 3, -3, 2, -1, 3, 1, 2, 3, 2, -1, -3, -1, 1, -3, 1, 3, -2, 1, 3, 1, 3, -3, 1, -2, 3, -1, -1, 3, -3, -3, 2, 1, -2, 2, 2, -3, -3, -1, 2, 1, -3, -1, 3, 0, 2, -3, 2, 0, -2, 1, 3, -3, -1, 3, 1, 1, 1, -3, 2, 0, 3, -3, 1, 1, 0, 0, 0, -1, 0, 2, 2]
private def exampleData : Inputs where
  a := fun _ _ k => rowA[k]?.getD 0
  b := fun _ _ k => colB[k]?.getD 0
  old := fun _ _ _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem tailMismatch :
    Grid.run sample jobs exampleData 0 1 0 = 0 ∧
    nv90 sample exampleData 0 ⟨1, by decide⟩ ⟨0, by decide⟩ = -32 ∧
    nv100 sample exampleData 0 ⟨1, by decide⟩ ⟨0, by decide⟩ = -32 := by
  have val : ((List.range 128).map (term exampleData 0 1 0)).sum = -32 := by decide +kernel
  have h := upstream sample exampleData 0 ⟨1,by decide⟩ ⟨0,by decide⟩
  have same : value sample exampleData 0 ⟨1,by decide⟩ ⟨0,by decide⟩ = -32 := by
    unfold value
    rw [ite_eq_left (by decide)]
    change ((((List.range 128).map (term exampleData 0 1 0)).sum : Int) : ℝ) = -32
    rw [val]
    norm_num
  exact ⟨by decide +kernel,h.1.trans same,h.2.trans same⟩

end Hcu.Masked.NV
#print axioms Hcu.Masked.NV.comparison
#print axioms Hcu.Masked.NV.tailMismatch
