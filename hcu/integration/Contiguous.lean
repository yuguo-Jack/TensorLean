import Hcu.Check.GridEntry
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

noncomputable section
namespace Hcu.Contiguous.NV
open Spec Spec.Numerics Feed
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

-- In the ASM_TN kernel the LDS operand contains the expert's weights
-- and the directly loaded operand contains token rows. The upstream
-- specification calls these operands B and A respectively.
structure Input (groups : ℕ) where
  token : ℕ → ℕ → Int
  weight : Fin groups → ℕ → ℕ → Int
  layout : ℕ → Nat
  alignment : ℕ

variable {g : ℕ} (x : Input g) (e : Fin g) (n : Nat) {m : Nat}

def problem (m : Nat) : MGroupedContiguousIn ℝ m 4096 (64*n) g where
  a := fun i k => x.token i k
  b := fun expert j k => x.weight expert j k
  grouped_layout := fun i => if x.layout i = 0xffffffff then -1 else (x.layout i : ℤ)
  mk_alignment := x.alignment

def data (y z : Nat) : Data where
  a := fun j => x.weight e (z+j)
  b := fun i => x.token (y+i)
  sa := fun _ => 1
  sb := fun _ => 1
  group := fun i => x.layout (y+i)

def prior (m : Nat) : Tensor ℝ [1,m,4096] := fun _ _ _ => 0

def nv90 (m : Nat) := (sm90_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedContiguous m 4096
    (64*n) g (fun _ => 0) false).f_machine (prior m) (problem x n m)
def nv100 (m : Nat) := (sm100_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedContiguous m 4096
    (64*n) g (fun _ => 0) false).f_machine (prior m) ⟨problem x n m,.identity⟩

variable (i : Fin m) (j : Fin 4096)

def ideal : ℝ := ((List.range (64*n)).map (fun k => x.weight e j k * x.token i k)).sum

private theorem castSum (f : ℕ → Int) (m : ℕ) :
    (∑ k : Fin m, (f k : ℝ)) = (((List.range m).map f).sum : Int) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (f k : ℝ))]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,List.range_succ]; simp

theorem upstream (head : x.layout (i.val / x.alignment * x.alignment) = e.val) (valid : e.val < 0xffffffff) :
    nv90 x n m 0 i j = ideal x e n i j ∧ nv100 x n m 0 i j = ideal x e n i j := by
  have group : (problem x n m).blockGroup i = e.val := by
    let start := i.val / x.alignment * x.alignment
    have small : start < m := lt_of_le_of_lt (Nat.div_mul_le_self i.val x.alignment) i.isLt
    unfold start at small
    simp only [MGroupedContiguousIn.blockGroup,Tensor.getOr,show (problem x n m).mk_alignment =
      x.alignment from rfl,dite_eq_left small]
    change (if x.layout start = 0xffffffff then (-1:ℤ) else (x.layout start:ℤ)) = e.val
    change x.layout start = e.val at head
    rw [head,ite_eq_right (Nat.ne_of_lt valid)]
  have ix : Tensor.asIndex? g ((e.val : ℕ) : ℤ) = some e := by
    simp [Tensor.asIndex?,e.isLt]
  have dot : (∑ k : Fin (64*n), (x.token i k : ℝ)*(x.weight e j k : ℝ)) =
      ideal x e n i j := by
    simpa only [Int.cast_mul,ideal,mul_comm] using
      castSum (fun k => x.weight e j k * x.token i k) (64*n)
  change (sm90_bf16_gemm.mGroupedWithPadding (problem x n m) 0 i j = _) ∧
    1 * sm100_bf16_gemm.mGroupedWithPadding (problem x n m) 0 i j = _
  have nn : ¬ (e.val:ℤ) < 0 := by omega
  simp only [sm90_bf16_gemm.mGroupedWithPadding,sm100_bf16_gemm.mGroupedWithPadding,
    group,nn,↓reduceIte,ix,one_mul]
  exact ⟨dot,dot⟩

def base (a : Nat) := a/256*256

def value : ℝ := Feed.result (data x e (base i) (base j)) n
  (Interior.owner (i%256) (j%256)) (Interior.source (i%256) (j%256))

theorem projected {c : Attention.Raw.Code} (ok : Tile c n) :
    value x e n i j = if x.layout i = 0xffffffff then 0 else ideal x e n i j := by
  have out := (ok.2.2.2.2.2 (i.val%256) (j.val%256) (by omega) (by omega)).2.2
    (data x e (base i) (base j))
  have ai : base i + i.val%256 = i.val := by unfold base; omega
  have aj : base j + j.val%256 = j.val := by unfold base; omega
  unfold value
  rw [out]
  by_cases pad : x.layout i = 0xffffffff <;> simp [Feed.spec,data,ai,aj,pad,ideal]


-- Every active row in this HCU tile uses the expert selected at its
-- start. Each NV block start must agree. A -1 in the middle of an
-- otherwise live block is masked in the HCU scale path only.
theorem comparison {c : Attention.Raw.Code} (ok : Tile c n)
    (start : x.layout (base i) = e.val)
    (same : x.layout (i.val/x.alignment*x.alignment) = x.layout (base i))
    (valid : e.val < 0xffffffff) :
    (value x e n i j = nv90 x n m 0 i j ∧ value x e n i j = nv100 x n m 0 i j) ↔
      (x.layout i = 0xffffffff → ideal x e n i j = 0) := by
  obtain ⟨a,b⟩ := upstream x e n i j (same.trans start) valid
  rw [projected x e n i j ok,a,b,and_self]
  by_cases pad : x.layout i = 0xffffffff <;> simp [pad,eq_comm]

-- N=K=4096, G=4. Keep the two selected block starts explicit.
theorem grouped {c : Attention.Raw.Code} (ok : Tile c 64)
    (a : Input 4) (b : Fin 4) (first : a.layout (base i) = b.val)
    (align : a.layout (i.val/a.alignment*a.alignment) = a.layout (base i)) :
    (value a b 64 i j = nv90 a 64 m 0 i j ∧ value a b 64 i j = nv100 a 64 m 0 i j) ↔
      (a.layout i = 0xffffffff → ideal a b 64 i j = 0) :=
  comparison a b 64 i j ok first align (by omega)

-- One expert and no padding give the ordinary overwrite operation.
-- This maps the operation to the grouped CO, not a separate host API.
variable (z : Input 1) (old : Tensor ℝ [1,m,4096])

def plain (m : Nat) : NormalIn ℝ m 4096 4096 where
  a := fun i k => z.token i k
  b := fun j k => z.weight 0 j k

def plain90 (acc : Bool) := (sm90_bf16_gemm_impl_spec (𝕜:=ℝ) .normal m 4096
    4096 1 (fun _ => 0) acc).f_machine old (plain z m)
def plain100 (acc : Bool) := (sm100_bf16_gemm_impl_spec (𝕜:=ℝ) .normal m 4096
    4096 1 (fun _ => 0) acc).f_machine old ⟨plain z m,.identity⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem ordinary {c : Attention.Raw.Code} (ok : Tile c 64)
    (active : ∀ r : Fin m, z.layout r = 0) :
    (value z 0 64 i j = plain90 z old false 0 i j ∧
     value z 0 64 i j = plain100 z old false 0 i j) ∧
    ((value z 0 64 i j = plain90 z old true 0 i j ∧
      value z 0 64 i j = plain100 z old true 0 i j) ↔ old 0 i j = 0) := by
  have dot : (∑ k : Fin 4096, (z.token i k : ℝ)*(z.weight 0 j k : ℝ)) =
      ideal z 0 64 i j := by
    simpa only [Int.cast_mul,ideal,mul_comm] using
      castSum (fun k => z.weight 0 j k * z.token i k) 4096
  let p := ∑ k : Fin 4096, (z.token i k : ℝ)*(z.weight 0 j k : ℝ)
  rw [projected z 0 64 i j ok,active i,ite_eq_right (by decide : (0:ℕ) ≠ 0xffffffff)]
  change (ideal z 0 64 i j = p ∧ ideal z 0 64 i j = 1*p) ∧
    ((ideal z 0 64 i j = old 0 i j + p ∧ ideal z 0 64 i j = old 0 i j + 1*p) ↔ _)
  simp [p,dot]

-- A row inside the first live block is marked as padding. All
-- multipliers are one. This is a difference between the two modeled
-- specifications; it does not assert an invalid write or a device bug.
def padded : Input 4 where
  token := fun _ _ => 1
  weight := fun _ _ _ => 1
  layout := fun r => if r = 1 then 0xffffffff else 0
  alignment := 128

def S90 := sm90_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedContiguous 256 4096
    4096 4 (fun _ => 0) false
def S100 := sm100_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedContiguous 256 4096
    4096 4 (fun _ => 0) false

set_option maxRecDepth 8192 in
theorem preconditions :
    S90.Pre (prior 256) (problem padded 64 256) ∧
    S100.Pre (prior 256) ⟨problem padded 64 256,.identity⟩ := by
  let p := problem padded 64 256
  have valid : GemmIn.Valid (𝕜:=ℝ) (M:=256) (N:=4096) (K:=4096) (G:=4)
      (Ks:=fun _ => 0) .mGroupedContiguous p := by
    refine ⟨by decide,?_⟩
    intro row
    have group : p.blockGroup row = 0 := by
      have small : row.val/128*128 < 256 := by omega
      simp only [MGroupedContiguousIn.blockGroup,Tensor.getOr,
        show p.mk_alignment = 128 from rfl,dite_eq_left small]
      change (if (if row.val/128*128 = 1 then 0xffffffff else 0 : Nat) = 0xffffffff
        then (-1:ℤ) else ((if row.val/128*128 = 1 then 0xffffffff else 0 : Nat):ℤ)) = 0
      rw [ite_eq_right (by omega : row.val/128*128 ≠ 1)]
      decide
    have cases : p.grouped_layout row = (-1:ℤ) ∨ p.grouped_layout row = (0:ℤ) := by
      by_cases h : row.val = 1 <;> simp [p,problem,padded,h]
    rcases cases with a | a
    · exact ⟨Or.inl a,fun h => by change (0:ℤ) ≤ p.grouped_layout row at h; rw [a] at h; exact False.elim ((by decide : ¬(0:ℤ) ≤ -1) h)⟩
    · exact ⟨Or.inr ⟨by rw [show p.grouped_layout[row] = (0:ℤ) from a],
        by rw [show p.grouped_layout[row] = (0:ℤ) from a]; decide⟩, fun _ => group.trans a.symm⟩
  have within : GemmIn.Within (𝕜:=ℝ) (M:=256) (N:=4096) (K:=4096) (G:=4)
      (Ks:=fun _ => 0) sigmaRange .mGroupedContiguous p := by
    have h : |(1:ℝ)| ≤ sigmaRange := by norm_num [sigmaRange]
    exact ⟨fun _ _ => by simpa [p,problem,padded] using h,
           fun _ _ _ => by simpa [p,problem,padded] using h⟩
  exact ⟨⟨valid,within⟩,⟨valid,⟨(by intro h; cases h),within⟩⟩⟩

set_option maxRecDepth 8192 in
theorem padding {c : Attention.Raw.Code} (ok : Tile c 64) :
    value padded 0 64 (1 : Fin 256) 0 = 0 ∧
    nv90 padded 64 256 0 1 0 = 4096 ∧ nv100 padded 64 256 0 1 0 = 4096 := by
  have h := upstream padded 0 64 (1 : Fin 256) 0 (by decide) (by decide)
  have k : ideal padded 0 64 (1 : Fin 256) 0 = 4096 := by
    have ones (m : ℕ) : ((List.range m).map (fun _ => (1 : Int) * 1)).sum = (m : Int) := by
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,ih]; simp
    have eq := ones 4096
    change ((((List.range 4096).map (fun _ => (1 : Int) * 1)).sum : Int) : ℝ) = 4096
    rw [eq]
    norm_num
  rw [projected padded 0 64 (1 : Fin 256) 0 ok,h.1,h.2,k]
  exact ⟨ite_eq_left (by decide),rfl,rfl⟩

-- Instantiate these conclusions with the very same decoded Tile used
-- by the control, address and store checks in the CO replay.
def Contract (c : Attention.Raw.Code) :=
  (∀ {m : Nat} (i : Fin m) (j : Fin 4096) (a : Input 4) (b : Fin 4),
      a.layout (base i) = b.val →
      a.layout (i.val/a.alignment*a.alignment) = a.layout (base i) →
      ((value a b 64 i j = nv90 a 64 m 0 i j ∧ value a b 64 i j = nv100 a 64 m 0 i j) ↔
        (a.layout i = 0xffffffff → ideal a b 64 i j = 0))) ∧
  (∀ {m : Nat} (i : Fin m) (j : Fin 4096) (z : Input 1) (old : Tensor ℝ [1,m,4096]),
      (∀ r : Fin m, z.layout r = 0) →
      (value z 0 64 i j = plain90 z old false 0 i j ∧
       value z 0 64 i j = plain100 z old false 0 i j) ∧
      ((value z 0 64 i j = plain90 z old true 0 i j ∧
        value z 0 64 i j = plain100 z old true 0 i j) ↔ old 0 i j = 0)) ∧
  (S90.Pre (prior 256) (problem padded 64 256) ∧
    S100.Pre (prior 256) ⟨problem padded 64 256,.identity⟩) ∧
  (value padded 0 64 (1 : Fin 256) 0 = 0 ∧
    nv90 padded 64 256 0 1 0 = 4096 ∧ nv100 padded 64 256 0 1 0 = 4096) ∧ Tile c 64

theorem checked {c : Attention.Raw.Code} (ok : Tile c 64) : Contract c :=
  ⟨fun i j => grouped i j ok,fun i j z old => ordinary i j z old ok,preconditions,padding ok,ok⟩


-- In these concrete launches the layout lookup uses the byte address
-- for the same block start as the HCU expression in the comparison.
def ComparedGrid (c : Attention.Raw.Code) :=
  Contract c ∧ ∃ g, Entry.graph c = some g ∧ Entry.Complete c g ∧
    ∀ m, m ∈ [1,8,11] → ∀ (ext : Bool) (i : Fin (256*m)) (j : Fin 4096)
      (a : Input 4) (e : Fin 4), a.layout (base i) = e.val →
      a.layout (i.val/a.alignment*a.alignment) = a.layout (base i) →
      Entry.Cell c g ext m (a.layout (base i)) i j ∧
      ((value a e 64 i j = nv90 a 64 (256*m) 0 i j ∧
        value a e 64 i j = nv100 a 64 (256*m) 0 i j) ↔
        (a.layout i = 0xffffffff → ideal a e 64 i j = 0))

theorem joined {c : Attention.Raw.Code} (ok : Entry.Whole c) : ComparedGrid c := by
  obtain ⟨grid,_,g,hg,steps,cells⟩ := ok
  refine ⟨checked grid.2.1,g,hg,steps,?_⟩
  intro m hm ext i j a e first align
  exact ⟨cells m hm ext _ i j (first ▸ e.isLt : a.layout (base i) < 4) i.isLt j.isLt,
    grouped i j grid.2.1 a e first align⟩

#print axioms joined
#print axioms checked
#print axioms preconditions
#print axioms padding

#print axioms comparison
#print axioms grouped
#print axioms ordinary
end Hcu.Contiguous.NV
end
