import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
-- Insert the audited real and grid definitions here.

namespace Hcu.Contiguous.Budget
open Hcu.Accumulation
open Spec.Numerics

-- Keep the proof symbolic. Expanding a rational power with exponent
-- 256 during elaboration would produce a large, unnecessary numeral.
theorem geometric (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) from by positivity) (sq_nonneg x)]

theorem rates {u : ℝ} (pos : 0 ≤ u) (small : u ≤ 1/2^18) :
    (1+Alignment.rel u)^256 ≤ 32/31 ∧ Alignment.floor u ≤ 3/2^150 := by
  obtain ⟨r,b,_⟩ := Alignment.nonneg pos
  have hi : Alignment.rate u ≤ 1/20000 := by
    norm_num [Alignment.rate, rel32, FloatFormat.p, FloatFormat.fp32]
    linarith
  have rel : Alignment.rel u ≤ 1/8192 := by
    unfold Alignment.rel
    nlinarith
  constructor
  · have g := geometric _ b 256
    have sz := mul_le_mul_of_nonneg_left (show (31:ℝ)/32 ≤ 1 - (↑(256:ℕ):ℝ)*Alignment.rel u
      from by push_cast; linarith) (show 0 ≤ (1+Alignment.rel u)^256 from by positivity)
    linarith only [sz.trans g]
  · unfold Alignment.floor
    norm_num [floor32,FloatFormat.p,FloatFormat.emin,FloatFormat.fp32]
    linarith

theorem scaled (f c : ℕ → ℝ) (u y : ℝ) (pos : 0 ≤ u) (small : u ≤ 1/2^18)
    (run : Alignment.Run f c 256 u) (cast : |y-c 256| ≤ rel16 * |c 256| + floor16) :
    |y - partialSum f 16 256| ≤
      88/1000 * partialSum (fun k => |f k|) 16 256 + 1/2^126 := by
  obtain ⟨_,hr,ht⟩ := Alignment.nonneg pos
  obtain ⟨growthMax,tiny⟩ := rates pos small
  have budget := traceCast f c 256 _ _ hr ht (Alignment.trace f pos run) y cast
  let mass := partialSum (fun k => |f k|) 16 256
  have mag : |partialSum f 16 256| ≤ mass := Finset.abs_sum_le_sum_abs _ _
  have m0 : 0 ≤ mass := le_trans (abs_nonneg _) mag
  have major : growth 256 (Alignment.rel u) (Alignment.floor u) mass ≤
      (32/31-1)*mass + 256*(32/31)*(3/2^150) := by
    unfold growth
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right growthMax 1) m0)
      (mul_le_mul (mul_le_mul_of_nonneg_left growthMax (by norm_num)) tiny ht (by norm_num))
  apply budget.trans
  change _ ≤ 88/1000 * mass + _
  have rb : (rel16:ℝ) = 1/256 := by norm_num [rel16,FloatFormat.bf16,FloatFormat.p]
  have fb : (floor16:ℝ) = 1/2^134 := by
    norm_num [floor16,FloatFormat.bf16,FloatFormat.p,FloatFormat.emin]
  rw [rb,fb]
  linarith only [major,mag,m0]

#print axioms scaled
end Hcu.Contiguous.Budget

noncomputable section
namespace Hcu.Contiguous.Budget
open Hcu.Accumulation Spec Spec.Numerics
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

def extend (f : Fin 4096 → ℝ) (k : ℕ) := if h : k < 4096 then f ⟨k,h⟩ else 0
def physical (f : Fin 4096 → ℝ) (k : ℕ) := extend f (Feed.logical k)

private theorem listSum (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,List.range_succ]; simp

theorem reorder (f : Fin 4096 → ℝ) :
    partialSum (physical f) 16 256 = ∑ k, f k := by
  have aux : (∑ k : Fin 4096, f k) = ∑ k ∈ Finset.range 4096, extend f k := by
    rw [← Fin.sum_univ_eq_sum_range (extend f)]
    exact Finset.sum_congr rfl fun k _ => by simp only [extend,dite_eq_left k.isLt]
  rw [aux,partialSum,listSum,listSum]
  have h := ((Feed.order 64).map (extend f)).sum_eq
  rw [List.map_map] at h
  exact h

variable {m : Nat} (a : MGroupedContiguousIn ℝ m 4096 4096 4)
  (i : Fin m) (j : Fin 4096) (e : Fin 4)

def terms (k : Fin 4096) : ℝ := a.a i k * a.b e j k

def sm90 := (sm90_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedContiguous m 4096
    4096 4 (fun _ => 0) false).f_machine (NV.prior m) a 0 i j
def sm100 := (sm100_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedContiguous m 4096
    4096 4 (fun _ => 0) false).f_machine (NV.prior m) ⟨a,.identity⟩ 0 i j

def magnitude : MGroupedContiguousIn ℝ m 4096 4096 4 :=
  GemmIn.abs (𝕜:=ℝ) (M:=m) (N:=4096) (K:=4096) (G:=4) (Ks:=fun _ => 0) .mGroupedContiguous a

set_option maxRecDepth 16384 in
theorem spec (head : a.blockGroup i = e.val) :
    sm90 a i j = ∑ k, terms a i j e k ∧ sm100 a i j = ∑ k, terms a i j e k := by
  have ix : Tensor.asIndex? 4 ((e.val : ℕ) : ℤ) = some e := by
    simp [Tensor.asIndex?,e.isLt]
  have nn : ¬ (e.val:ℤ) < 0 := by omega
  change (sm90_bf16_gemm.mGroupedWithPadding a 0 i j = _) ∧
    1 * sm100_bf16_gemm.mGroupedWithPadding a 0 i j = _
  simp only [sm90_bf16_gemm.mGroupedWithPadding,sm100_bf16_gemm.mGroupedWithPadding,
    head,nn,↓reduceIte,ix,one_mul]
  have dot : (∑ k : Fin 4096, a.a i k * a.b e j k) = ∑ k, terms a i j e k := by
    unfold terms; rfl
  unfold terms
  exact ⟨dot,dot⟩

theorem measured (head : a.blockGroup i = e.val) :
    let s := partialSum (fun k => |physical (terms a i j e) k|) 16 256
    sm90 (magnitude a) i j = s ∧ sm100 (magnitude a) i j = s := by
  have hh : (magnitude a).blockGroup i = e.val := head
  obtain ⟨u,v⟩ := spec (magnitude a) i j e hh
  have same : (fun k => |physical (terms a i j e) k|) = physical (terms (magnitude a) i j e) := by
    funext k
    unfold physical extend
    split
    · simp only [terms,abs_mul]; rfl
    · exact abs_zero
  dsimp only
  rw [same,reorder]
  exact ⟨u,v⟩

def fits (y ref scale : ℝ) := |y-ref| ≤ 88/1000 * |scale| + 1/2^126

theorem within (head : a.blockGroup i = e.val) (c : ℕ → ℝ) (u y : ℝ)
    (pos : 0 ≤ u) (small : u ≤ 1/2^18)
    (run : Alignment.Run (physical (terms a i j e)) c 256 u)
    (cast : |y-c 256| ≤ rel16 * |c 256| + floor16) :
    fits y (sm90 a i j) (sm90 (magnitude a) i j) ∧
    fits y (sm100 a i j) (sm100 (magnitude a) i j) := by
  have bound := scaled _ _ _ _ pos small run cast
  rw [reorder] at bound
  obtain ⟨r,s⟩ := spec a i j e head
  obtain ⟨l,z⟩ := measured a i j e head
  rw [r,s,l,z,and_self]
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) le_rfl)


def Tolerated (code : Attention.Raw.Code) :=
  NV.ComparedGrid code ∧ ∃ g, Entry.graph code = some g ∧
    ∀ m, m ∈ [1,8,11] → ∀ (ext : Bool) (a : MGroupedContiguousIn ℝ (256*m) 4096 4096 4)
      (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4), a.blockGroup i = e.val →
      a.grouped_layout ⟨NV.base i,by unfold NV.base; omega⟩ = e.val →
      a.grouped_layout i = e.val →
      Entry.Cell code g ext m (a.grouped_layout ⟨NV.base i,by unfold NV.base; omega⟩).toNat i j ∧
      ∀ c u y, 0 ≤ u → u ≤ 1/2^18 → Alignment.Run (physical (terms a i j e)) c 256 u →
        (let v := if a.grouped_layout i = -1 then 0 else c 256
         |y-v| ≤ rel16 * |v| + floor16) →
        fits y (sm90 a i j) (sm90 (magnitude a) i j) ∧
        fits y (sm100 a i j) (sm100 (magnitude a) i j)

theorem certify {code : Attention.Raw.Code} (ok : Entry.Whole code) : Tolerated code := by
  refine ⟨NV.joined ok,?_⟩
  obtain ⟨_,_,g,hg,_,cells⟩ := ok
  refine ⟨g,hg,?_⟩
  intro m hm ext a i j e head start lane
  refine ⟨cells m hm ext _ i j (by rw [start,Int.toNat_natCast]; exact e.isLt) i.isLt j.isLt,?_⟩
  intro c u y pos small run store
  apply within a i j e head c u y pos small run
  have active : a.grouped_layout i ≠ -1 := by
    rw [lane]
    exact ne_of_gt (lt_of_lt_of_le (by decide : (-1:ℤ) < 0) (Int.natCast_nonneg _))
  simpa only [active,↓reduceIte] using store

#print axioms certify

def active := NV.problem NV.switched 64 256

def Disagreement (code : Attention.Raw.Code) :=
  NV.Switch code ∧ ∀ (i : Fin 256) (j : Fin 4096), 128 ≤ i.val →
    ∀ y, fits y (NV.value NV.switched 0 64 i j) 4096 →
      ¬ fits y (sm90 active i j) (sm90 (magnitude active) i j) ∧
      ¬ fits y (sm100 active i j) (sm100 (magnitude active) i j)

-- Both tolerance intervals are disjoint. This also excludes the
-- measured BF16 word 0x4580 (4096), without a hardware error model.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem disagree {code : Attention.Raw.Code} (ok : Entry.Whole code) :
    Disagreement code := by
  have sw := NV.switchCase ok
  refine ⟨sw,?_⟩
  intro i j hi y close
  obtain ⟨_,_,_,_,cells⟩ := sw
  obtain ⟨_,_,_,_,head,n90,n100⟩ := cells i j hi
  have group : (magnitude active).blockGroup i = (1:Fin 4).val := by
    change active.blockGroup i = _
    have small : i.val/128*128 < 256 := by omega
    simp only [MGroupedContiguousIn.blockGroup,Tensor.getOr,
      show active.mk_alignment = 128 from rfl,dite_eq_left small]
    change (if i.val/128*128/128 = 0xffffffff then (-1:ℤ)
         else ((i.val/128*128/128:ℕ):ℤ)) = _
    rw [show i.val/128*128/128 = 1 by omega]
    decide
  obtain ⟨l,r⟩ := spec (magnitude active) i j 1 group
  have mass : (∑ k, terms (magnitude active) i j 1 k) = 8192 := by
    have terms2 (k : Fin 4096) : terms (magnitude active) i j 1 k = 2 := by
      change |((1:ℤ):ℝ)| * |(((1:ℤ)+1 : ℤ):ℝ)| = _
      norm_num
    calc
      _ = ∑ _ : Fin 4096, (2:ℝ) := Finset.sum_congr rfl (fun k _ => terms2 k)
      _ = 8192 := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]; norm_num
  change sm90 active i j = _ at n90
  change sm100 active i j = _ at n100
  rw [head] at close
  rw [l,r,mass,n90,n100,and_self]
  intro overlap
  have hi1 := (abs_le.mp close).2
  have lo2 := (abs_le.mp overlap).1
  norm_num at hi1 lo2
  linarith

#print axioms disagree

-- A product stream is constrained by the flat image and the two
-- executed wave files. No logical K or expert is given to the reader.
abbrev TensorIn (m : ℕ) := MGroupedContiguousIn ℝ (256*m) 4096 4096 4

def buffers {m} (a : TensorIn m) : GridMemory.Inputs ℝ m := ⟨a.a,a.b⟩

def Reads (code : Attention.Raw.Code) (g : Attention.Sync.Graph) (ext : Bool)
    {m : Nat} (a : TensorIn m) (rows : Nat → Nat) (i : Fin (256*m)) (j : Fin 4096)
    (f : Nat → ℝ) :=
  ∀ u, if u < 4096 then
    (GridBuffer.operands code g ext (buffers a) rows i j u).map
      (fun z => (z.1,z.2.1 * z.2.2)) = some (Dispatch.atCell Entry.output 4096 i j,f u)
  else f u = 0

def Source (code : Attention.Raw.Code) (g : Attention.Sync.Graph) :=
  ∀ m, m ∈ [1,8,11] → ∀ ext (rows : Nat → Nat) (a : TensorIn m) (i : Fin (256*m))
    (j : Fin 4096) (e : Fin 4), rows (i.val/256*256) = e.val →
    ∀ f, Reads code g ext a rows i j f ↔ f = physical (terms a i j e)

theorem source {code} (ok : GridBuffer.Supplied code) :
    ∃ g, Entry.graph code = some g ∧ Source code g := by
  obtain ⟨g,hg,all⟩ := ok
  refine ⟨g,hg,?_⟩
  intro m hm ext rows a i j e first f
  have iff (u : Nat) :
      (if u < 4096 then
        (GridBuffer.operands code g ext (buffers a) rows i j u).map
          (fun z => (z.1,z.2.1 * z.2.2)) = some (Dispatch.atCell Entry.output 4096 i j,f u)
       else f u = 0) ↔ f u = physical (terms a i j e) u := by
    by_cases hu : u < 4096
    · obtain ⟨k,hk,read⟩ := (all m hm ext rows i j e first).2 ℝ (buffers a) u hu
      rw [ite_eq_left hu,read]
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and,physical,extend,← hk,
        dite_eq_left k.isLt]
      exact eq_comm
    · have large : ¬Feed.logical u < 4096 := by unfold Feed.logical Masked.logicalK; omega
      simp only [ite_eq_right hu,physical,extend,dite_eq_right large]
  exact ⟨fun h => funext fun u => (iff u).mp (h u),fun eq u =>
    (iff u).mpr (congrFun eq u)⟩

def Arithmetic (f : ℕ → ℝ) (y : ℝ) :=
  ∃ c u, 0 ≤ u ∧ u ≤ 1/2^18 ∧ Alignment.Run f c 256 u ∧
    |y-c 256| ≤ rel16 * |c 256| + floor16

-- Existence in the conditional model, not a claim that a particular
-- device implements exact eight-product groups.
theorem inhabitedRun (f : ℕ → ℝ) :
    Arithmetic f (FloatFormat.bf16.round (grouped f 8 512)) := by
  let c := fun n => grouped f 8 (2*n)
  refine ⟨c,0,le_rfl,by norm_num,⟨?_,?_⟩,?_⟩
  · simp [c,grouped]
  · intro k _
    have one (t : ℕ) : Alignment.Half f t 0 (grouped f 8 t) (grouped f 8 (t+1)) := by
      apply Alignment.witness f (e:=0)
      · simp
      · rw [grouped,add_zero]
    exact ⟨_,one (2*k),by simpa only [c,mul_add,mul_one,add_assoc] using one (2*k+1)⟩
  · exact ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin (c 256)

-- Even with unit scales we must show that the lane reads the active
-- value, rather than the zero selected for a padded row.
def Stored (code : Attention.Raw.Code) (g : Attention.Sync.Graph) (ext : Bool)
    (m i j : Nat) (rows : Nat → Nat) (f : ℕ → ℝ) (y : ℝ) :=
  ∃ p last u, GridScale.factors code g ext m i j rows (fun _ _ => (1:ℝ)) (fun _ => 1) 0 = some p ∧
    0 ≤ u ∧ u ≤ 1/2^18 ∧
    GridFold.Run (Interior.source (i%256) (j%256)) 64
      (fun k a b => ∃ z, Alignment.Half f (2*k) u a z ∧ Alignment.Half f (2*k+1) u z b)
      0 last ∧
    (let v := (p.1*p.2)*last
     |y-v| ≤ rel16 * |v| + floor16)

def UnitScales (code : Attention.Raw.Code) (g : Attention.Sync.Graph) :=
  ∀ m, m ∈ [1,8,11] → ∀ ext i j (rows : Nat → Nat), i < 256*m → j < 4096 →
    rows (i/256*256) < 4 → rows i ≠ 0xffffffff →
    ∀ f y, Stored code g ext m i j rows f y ↔ Arithmetic f y

theorem unitScales {code g} (ok : GridScale.Certified code) (hg : Entry.graph code = some g) :
    UnitScales code g := by
  obtain ⟨_,_,g',hg',all⟩ := ok
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  intro m hm ext i j rows hi hj he active f y
  obtain ⟨_,_,scale⟩ := all m hm ext i j rows hi hj he
  simp only [GridScale.Cell,Dispatch.writer] at scale
  obtain ⟨_,_,_,_,_,_,_,_,values⟩ := scale
  have pair := values ℝ (fun _ _ => 1) (fun _ => 1) 0
  rw [ite_eq_right active] at pair
  have hr : Interior.source (i%256) (j%256) < 128 :=
    (Interior.onto _ _ (by omega : i%256 < 256) (by omega : j%256 < 256)).2.1
  constructor
  · rintro ⟨p,last,u,fetch,pos,lim,run,cast⟩
    rw [pair] at fetch
    cases fetch
    obtain ⟨c,init,stop,steps⟩ := GridFold.chain hr run
    refine ⟨c,u,pos,lim,⟨init,steps⟩,?_⟩
    change c 256 = last at stop
    rw [stop]
    simpa only [one_mul] using cast
  · rintro ⟨c,u,pos,lim,run,cast⟩
    exact ⟨_,c 256,u,pair,pos,lim,GridFold.run hr ⟨c,run.1,rfl,run.2⟩,
      by simpa only [one_mul] using cast⟩

def AcceptedReads (code : Attention.Raw.Code) (g : Attention.Sync.Graph) :=
  ∀ m, m ∈ [1,8,11] → ∀ ext (rows : Nat → Nat) (a : TensorIn m) (i : Fin (256*m))
    (j : Fin 4096) (e : Fin 4), rows (i.val/256*256) = e.val →
      rows i = e.val → a.blockGroup i = e.val → a.grouped_layout i = e.val →
      ∀ f y, Reads code g ext a rows i j f → Stored code g ext m i j rows f y →
        fits y (sm90 a i j) (sm90 (magnitude a) i j) ∧
        fits y (sm100 a i j) (sm100 (magnitude a) i j)

theorem agrees {code g} (src : Source code g) (unit : UnitScales code g) : AcceptedReads code g := by
  intro m hm ext rows a i j e first lane head _ f y data written
  have run := (unit m hm ext i j rows i.isLt j.isLt (by rw [first]; exact e.isLt)
    (by rw [lane]; omega) f y).mp written
  obtain rfl := (src m hm ext rows a i j e first f).mp data
  obtain ⟨c,u,pos,hi,run,cast⟩ := run
  exact within a i j e head c u y pos hi run cast

def RejectedReads (code : Attention.Raw.Code) (g : Attention.Sync.Graph) :=
  ∀ (i : Fin 256) (j : Fin 4096), 128 ≤ i.val →
    (∃ f y, Reads code g true (m:=1) active NV.switched.layout i j f ∧
      Stored code g true 1 i j NV.switched.layout f y) ∧
    ∀ f y, Reads code g true (m:=1) active NV.switched.layout i j f →
      Stored code g true 1 i j NV.switched.layout f y →
      ¬ fits y (sm90 active i j) (sm90 (magnitude active) i j) ∧
      ¬ fits y (sm100 active i j) (sm100 (magnitude active) i j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem refutes {code g} (src : Source code g) (unit : UnitScales code g)
    (bad : Disagreement code) :
    RejectedReads code g := by
  intro i j hi
  obtain ⟨_,_,_,_,cells⟩ := bad.1
  obtain ⟨lane,first,_,_,val,_⟩ := cells i j hi
  have lift := src 1 (by simp) true NV.switched.layout active i j 0 first
  have relation := unit 1 (by simp) true i j NV.switched.layout i.isLt j.isLt
    (by change NV.switched.layout (NV.base i) < 4; rw [first]; decide)
    (by rw [lane]; decide)
  refine ⟨⟨_,_,(lift _).mpr rfl,(relation _ _).mpr (inhabitedRun _)⟩,?_⟩
  intro f y record written
  have arith := (relation f y).mp written
  obtain rfl := (lift f).mp record
  obtain ⟨c,u,pos,hiu,run,cast⟩ := arith
  apply bad.2 i j hi
  have bound := scaled _ _ _ _ pos hiu run cast
  have one (k : Fin 4096) : terms active i j 0 k = 1 := by
    change ((1:ℤ):ℝ) * (((0:ℤ)+1:ℤ):ℝ) = _
    norm_num
  have dot : (∑ k, terms active i j 0 k) = 4096 := by
    simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num
  have eq : (fun k => |physical (terms active i j 0) k|) = physical (terms active i j 0) := by
    funext k
    unfold physical extend
    split
    · rw [one,abs_one]
    exact abs_zero
  rw [eq,reorder,dot] at bound
  rw [val]
  simpa only [fits,abs_of_pos (by norm_num : (0:ℝ)<4096)] using bound

def ReadResult (code : Attention.Raw.Code) :=
  ∃ g, Entry.graph code = some g ∧ Source code g ∧ UnitScales code g ∧ AcceptedReads code g ∧ RejectedReads code g

theorem readResult {code} (ok : Entry.Whole code) (metaOk : GridScale.Certified code)
    (loads : GridBuffer.Core code) :
    ReadResult code := by
  obtain ⟨g,hg,src⟩ := source (GridBuffer.supplied (Entry.reading ok) loads)
  have unit := unitScales metaOk hg
  exact ⟨g,hg,src,unit,agrees src unit,refutes src unit (disagree ok)⟩

#print axioms readResult

#print axioms within
end Hcu.Contiguous.Budget
end
