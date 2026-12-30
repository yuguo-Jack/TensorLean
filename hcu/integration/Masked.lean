import Hcu.Gfx.Correct
import Hcu.Check.SmallDot
import Spec.Numerics.FloatFormat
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

open Spec.Numerics SmallDot

-- For the tested range the fp32 quantum divides one, including at zero.
-- Work with TensorLean's explicit ties-to-even definition.
theorem small32 (a : ℤ) (ha : a.natAbs ≤ 36864) :
    FloatFormat.fp32.round (a : ℝ) = (a : ℝ) := by
  let e := max (Int.log 2 |(a : ℝ)|) (-126)
  have upper : e ≤ 23 := by
    apply max_le _ (by decide)
    by_cases h : a = 0
    · simp [h]
    have pos : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h)
    have below : |(a : ℝ)| < (2 : ℝ) ^ (24 : ℤ) := by
      have b : |a| ≤ (36864 : ℤ) := by rw [abs_le]; omega
      have c : |(a : ℝ)| ≤ (36864 : ℝ) := by exact_mod_cast b
      exact c.trans_lt (by norm_num)
    have lower := Int.zpow_log_le_self (b := 2) (by norm_num) pos
    rw [Nat.cast_ofNat] at lower
    by_contra bad
    exact (not_le.mpr below) ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans lower)
  let d := (23-e).toNat
  let u := (2 : ℝ) ^ (e-23)
  have hu : u ≠ 0 := (zpow_pos (by norm_num) _).ne'
  have uq : u = ((2 : ℝ) ^ d)⁻¹ := by
    unfold u
    rw [show e-23 = -(d : ℤ) by unfold d; omega, zpow_neg, zpow_natCast]
  have div : (a : ℝ) / u = ((a * 2^d : ℤ) : ℝ) := by
    rw [uq,div_inv_eq_mul]
    push_cast
    rfl
  have intRound (v : ℤ) : roundEven (v : ℝ) = v := by
    simp [roundEven]
  change u * (roundEven ((a : ℝ) / u) : ℝ) = _
  rw [div,intRound,← div,mul_div_cancel₀ _ hu]

-- This is an actual floating-point expression tree, including product rounding.
-- Its topology and leaf order can vary with the MMAC implementation.
def fpTree (f : ℕ → ℤ) : Tree → ℝ
  | .zero => 0
  | .leaf k => FloatFormat.fp32.round (f k : ℝ)
  | .add l r => FloatFormat.fp32.round (fpTree f l + fpTree f r)

theorem exact32 (f : ℕ → ℤ) (t : Tree) (n : (indices t).length ≤ 4096)
    (bound : ∀ k ∈ indices t, (f k).natAbs ≤ 9) :
    fpTree f t = (SmallDot.eval f id t : ℝ) := by
  have preserves : Preserves id := fun _ _ => rfl
  induction t with
  | zero => simp [fpTree,SmallDot.eval]
  | leaf k =>
    exact small32 _ ((bound k (by simp [indices])).trans (by decide))
  | add l r il ir =>
    have total := (exactTree f preserves (.add l r) n bound).2
    simp only [indices,List.length_append] at n total
    simp only [SmallDot.eval,id_eq] at total
    rw [fpTree,il (by omega) (fun k h => bound k (List.mem_append_left _ h)),
      ir (by omega) (fun k h => bound k (List.mem_append_right _ h)),← Int.cast_add,
      small32 _ (by omega)]
    rfl

theorem tensorWriteback {ts : List Grid.Tile} (ok : Memory.Safe s ts)
    (n : 128*s.depth ≤ 4096) (active : i.val < valid s e)
    (bound : ∀ k, k < 128*s.depth → (x.a e i k).natAbs ≤ 3 ∧ (x.b e j k).natAbs ≤ 3)
    (t : Tree) (perm : (indices t).Perm (List.range (128*s.depth))) :
    let acc := fpTree (term x e i j) t
    acc = (Grid.run s ts x e i j : ℝ) ∧ |acc| ≤ 36864 ∧
      FloatFormat.bf16.round acc = FloatFormat.bf16.round (nv90 s x e i j) ∧
      FloatFormat.bf16.round acc = FloatFormat.bf16.round (nv100 s x e i j) := by
  intro acc
  have len := perm.length_eq
  rw [List.length_range] at len
  have closed := exactDot ok.1.1 n x e i j e.isLt i.isLt j.isLt active bound id
    (fun _ _ => rfl) t perm
  have eq : acc = (Grid.run s ts x e i j : ℝ) := by
    unfold acc
    rw [exact32 _ _ (by omega) _,closed.1]
    intro k hk
    obtain ⟨a,b⟩ := bound k (List.mem_range.mp (perm.mem_iff.mp hk))
    unfold term
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul a b
  have b : |Grid.run s ts x e i j| ≤ (36864 : ℤ) := by
    have := closed.2
    rw [abs_le]
    omega
  have same := (comparison s x e i j ok).mpr (fun bad => False.elim (Nat.not_le.mpr active bad))
  rw [eq,← same.1,← same.2]
  exact ⟨rfl,by exact_mod_cast b,rfl,rfl⟩

-- Refinement from actual successful decoded executions. The inactive
-- scheduled tail is observable and cannot be dropped from the statement.
theorem decoded {ws a jobs} (exec : Gfx.Correct ws a jobs)
    (u : Grid.Inputs) (g : Fin 2) (r : Fin a.shape.m) (c : Fin (256*a.shape.panels)) :
    ∃ mem, Gfx.launch ws a = .ok mem ∧
      ∃ packet, Gfx.cell a mem g r c = some packet ∧
      (let out : ℝ := Gfx.denote a u g r c packet
       (out = nv90 a.shape u g r c ∧ out = nv100 a.shape u g r c) ↔
        (valid a.shape g ≤ r.val → r.val/64*64 < valid a.shape g → ideal a.shape u g r c = 0)) := by
  obtain ⟨m,run,_,_,_,_,_,safe,_,point⟩ := exec
  obtain ⟨pack,h⟩ := point g r c g.isLt r.isLt c.isLt
  refine ⟨m,run,_,pack,?_⟩
  have read := h u
  rw [pack,Option.map_some,Option.some.injEq,
      ← Grid.correct safe.1.1 u g r c g.isLt r.isLt c.isLt] at read
  dsimp only
  rw [read]
  exact comparison a.shape u g r c safe

theorem decodedActive {ws a jobs} (exec : Gfx.Correct ws a jobs)
    (u : Grid.Inputs) (g : Fin 2) (r : Fin a.shape.m) (c : Fin (256*a.shape.panels))
    (n : 128*a.shape.depth ≤ 4096) (active : r.val < valid a.shape g)
    (bound : ∀ k, k < 128*a.shape.depth → (u.a g r k).natAbs ≤ 3 ∧ (u.b g c k).natAbs ≤ 3)
    (t : Tree) (perm : (indices t).Perm (List.range (128*a.shape.depth))) :
    ∃ mem, Gfx.launch ws a = .ok mem ∧
      ∃ packet, Gfx.cell a mem g r c = some packet ∧
      (let acc := fpTree (term u g r c) t
       acc = (Gfx.denote a u g r c packet : ℝ) ∧ |acc| ≤ 36864 ∧
         FloatFormat.bf16.round acc = FloatFormat.bf16.round (nv90 a.shape u g r c) ∧
         FloatFormat.bf16.round acc = FloatFormat.bf16.round (nv100 a.shape u g r c)) := by
  obtain ⟨m,run,_,_,_,_,_,safe,_,point⟩ := exec
  obtain ⟨pack,h⟩ := point g r c g.isLt r.isLt c.isLt
  refine ⟨m,run,_,pack,?_⟩
  have read := h u
  rw [pack,Option.map_some,Option.some.injEq,
      ← Grid.correct safe.1.1 u g r c g.isLt r.isLt c.isLt] at read
  dsimp only
  rw [read]
  exact tensorWriteback a.shape u g r c safe n active bound t perm

end Hcu.Masked.NV
#print axioms Hcu.Masked.NV.decoded
#print axioms Hcu.Masked.NV.decodedActive
#print axioms Hcu.Masked.NV.comparison
#print axioms Hcu.Masked.NV.tailMismatch
#print axioms Hcu.Masked.NV.tensorWriteback
