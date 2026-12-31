import Hcu.Gfx.Correct
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm
-- Insert the checked Accumulation.lean definitions here.

noncomputable section
namespace Hcu.Masked.Packet
open Spec Spec.Numerics Grid Hcu.Accumulation
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

-- Inputs denote decoded finite BF16 values. The theorem also works for
-- arbitrary real-valued sources in the unbounded-exponent rounding model.
structure Values where
  a : ℕ → ℕ → ℕ → ℝ
  b : ℕ → ℕ → ℕ → ℝ
  old : ℕ → ℕ → ℕ → ℝ

variable (a : Gfx.Input) (x : Values)

def operands : MGroupedMaskedIn ℝ a.shape.m a.n a.k 2 where
  a := fun g i k => x.a g i k
  b := fun g j k => x.b g j k
  masked_m := fun g => valid a.shape g
  block_m := 64

def prior : Tensor ℝ [2,a.shape.m,a.n] := fun g i j => x.old g i j

def sm90 := (sm90_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedMasked a.shape.m a.n
    a.k 2 (fun _ => 0) false).f_machine (prior a x) (operands a x)

def sm100 := (sm100_bf16_gemm_impl_spec (𝕜:=ℝ) .mGroupedMasked a.shape.m a.n
    a.k 2 (fun _ => 0) false).f_machine (prior a x) ⟨operands a x,.identity⟩

-- No identification between the physical product order and logical K is
-- made here. Each output may use any permutation of the entire K axis.
def products (order : Equiv.Perm (Fin a.k)) (g i j k : ℕ) : ℝ :=
  if h : k < a.k then
    let l := order ⟨k,h⟩
    x.a g i l * x.b g j l
  else 0

def budget (f : ℕ → ℝ) (width n : ℕ) :=
  let E := growth n rel32 floor32 (∑ k ∈ Finset.range n, |group f width k|)
  E + (rel16 * (|partialSum f width n| + E) + floor16)

-- Decode the location and length from the actual packet. The value of an
-- unwritten row is the prior destination, not a rounded dot.
def result (order : Equiv.Perm (Fin a.k)) (width g i j : ℕ) : Gfx.Packet → ℝ
  | .keep => x.old g i j
  | .zero => 0
  | .dots first n =>
    let q := first + j%8
    let f := products a x order (q/a.n/a.shape.m) (q/a.n%a.shape.m) (q%a.n)
    FloatFormat.bf16.round (grouped f width (n/width))

variable (order : Equiv.Perm (Fin a.k)) (g : Fin 2) (i : Fin a.shape.m) (j : Fin a.n)
    (width n : ℕ)

theorem total (full : width*n = a.k) :
    partialSum (products a x order g i j) width n =
      ∑ k : Fin a.k, x.a g i k * x.b g j k := by
  unfold partialSum
  rw [full,← Fin.sum_univ_eq_sum_range]
  have eq (k : Fin a.k) :
      products a x order g i j k = x.a g i (order k) * x.b g j (order k) := by
    simp [products,k.isLt]
  simp_rw [eq]
  exact Equiv.sum_comp order (fun k => x.a g i k * x.b g j k)

theorem outputs (full : width*n = a.k) (active : i.val < valid a.shape g) :
    sm90 a x g i j = partialSum (products a x order g i j) width n ∧
    sm100 a x g i j = partialSum (products a x order g i j) width n := by
  rw [total a x order g i j width n full]
  let dot := ∑ k : Fin a.k, x.a g i k * x.b g j k
  change (if decide (i.val/64*64 < valid a.shape g) then dot else x.old g i j) = _ ∧
    (if decide (i.val/64*64 < valid a.shape g) then 1*dot else x.old g i j) = _
  have h : i.val/64*64 < valid a.shape g := by omega
  simp [h,dot]

theorem activePacket (positive : 0 < width) (full : width*n = a.k)
    (active : i.val < valid a.shape g) :
    result a x order width g i j (Gfx.expected a g i j) =
      FloatFormat.bf16.round (grouped (products a x order g i j) width n) := by
  have q : Gfx.location a g i (j/8*8)+j%8 = (g.val*a.shape.m+i.val)*a.n+j.val := by
    unfold Gfx.location
    rw [Nat.add_assoc,Nat.div_add_mod' j.val 8]
  have quot {u v d : Nat} (lt : v < d) : (u*d+v)/d = u := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < d),
      Nat.div_eq_of_lt lt,Nat.zero_add]
  have rem {u v d : Nat} (lt : v < d) : (u*d+v)%d = v := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  have hi := i.isLt
  have runs : ¬(i.val ≥ a.shape.m ∨ i.val/64 ≥ (valid a.shape g+63)/64) := by omega
  have depth : a.k/width = n := by rw [← full,Nat.mul_div_cancel_left _ positive]
  simp only [Gfx.expected,classify,ite_eq_right runs,ite_eq_left active,result,q,
    quot j.isLt,quot i.isLt,rem j.isLt,rem i.isLt,depth]

theorem decodedError {ws jobs} (exec : Gfx.Correct ws a jobs)
    (positive : 0 < width) (full : width*n = a.k) (active : i.val < valid a.shape g) :
    ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧ ∃ packet, Gfx.cell a mem g i j = some packet ∧
      (let y := result a x order width g i j packet
       let B := budget (products a x order g i j) width n
       |y - sm90 a x g i j| ≤ B ∧ |y - sm100 a x g i j| ≤ B) := by
  obtain ⟨mem,done,_,_,_,_,_,_,_,out⟩ := exec
  refine ⟨mem,done,Gfx.allSchedules done,_,(out g i j g.isLt i.isLt j.isLt).1,?_⟩
  dsimp only
  obtain ⟨u,v⟩ := outputs a x order g i j width n full active
  rw [activePacket a x order g i j width n positive full active,u,v,and_self]
  exact groupedError _ _ _

theorem eight {ws jobs} (exec : Gfx.Correct ws a jobs) (active : i.val < valid a.shape g) :
    ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧ ∃ packet, Gfx.cell a mem g i j = some packet ∧
      (let y := result a x order 8 g i j packet
       let B := budget (products a x order g i j) 8 (16*a.shape.depth)
       |y - sm90 a x g i j| ≤ B ∧ |y - sm100 a x g i j| ≤ B) :=
  decodedError a x order g i j 8 (16*a.shape.depth) exec (by decide)
    (by unfold Gfx.Input.k; omega) active

-- The error on a masked row is not a rounding error. On a scheduled
-- tail the machine writes zero, whereas both upstream specifications
-- compute the dot. On an unscheduled row all three preserve old.
theorem inactive {ws jobs} (exec : Gfx.Correct ws a jobs)
    (masked : valid a.shape g ≤ i.val) :
    ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧ ∃ packet, Gfx.cell a mem g i j = some packet ∧
      (let y := result a x order width g i j packet
       let dot := ∑ k : Fin a.k, x.a g i k * x.b g j k
       let scheduled := i.val/64*64 < valid a.shape g
       y = (if scheduled then 0 else x.old g i j) ∧
       |y - sm90 a x g i j| = (if scheduled then |dot| else 0) ∧
       |y - sm100 a x g i j| = (if scheduled then |dot| else 0)) := by
  obtain ⟨mem,done,_,_,_,_,_,_,_,out⟩ := exec
  refine ⟨mem,done,Gfx.allSchedules done,_,(out g i j g.isLt i.isLt j.isLt).1,?_⟩
  dsimp only
  let dot := ∑ k : Fin a.k, x.a g i k * x.b g j k
  let ref := if i.val/64*64 < valid a.shape g then dot else x.old g i j
  have u : sm90 a x g i j = ref := by
    change (if decide (i.val/64*64 < valid a.shape g) then dot else x.old g i j) = _
    simp [ref]
  have v : sm100 a x g i j = ref := by
    change (if decide (i.val/64*64 < valid a.shape g) then 1*dot else x.old g i j) = _
    simp [ref]
  rw [u,v]
  have hi := i.isLt
  by_cases h : i.val/64*64 < valid a.shape g
  · have runs : ¬(i.val ≥ a.shape.m ∨ i.val/64 ≥ (valid a.shape g+63)/64) := by omega
    simp [Gfx.expected,classify,runs,not_lt.mpr masked,result,h,ref,dot]
  · have skip : i.val ≥ a.shape.m ∨ i.val/64 ≥ (valid a.shape g+63)/64 := by omega
    simp [Gfx.expected,classify,skip,result,h,ref]

-- Eliminate the unknown product permutation from the right hand side.
-- This is less sharp for cancellation, but needs no physical slot order.
def uniform (n : ℕ) :=
  let D := ∑ k : Fin a.k, x.a g i k * x.b g j k
  let M := ∑ k : Fin a.k, |x.a g i k * x.b g j k|
  let E := growth n rel32 floor32 M
  E + (rel16 * (|D| + E) + floor16)

theorem domination (full : width*n = a.k) :
    budget (products a x order g i j) width n ≤ uniform a x g i j n := by
  let f := products a x order g i j
  let m := fun l => |f l|
  have mag (steps : ℕ) :
      (∑ k ∈ Finset.range steps, |group f width k|) ≤ partialSum m width steps := by
    induction steps with
    | zero => simp [partialSum]
    | succ t ih =>
      rw [Finset.sum_range_succ,← sub_add_cancel (partialSum m width (t+1))
        (partialSum m width t),partialSum_step,add_comm (group m width t)]
      exact add_le_add ih (Finset.abs_sum_le_sum_abs _ _)
  have eqm : partialSum m width n = ∑ k : Fin a.k, |x.a g i k * x.b g j k| := by
    unfold partialSum
    rw [full,← Fin.sum_univ_eq_sum_range]
    have eq (k : Fin a.k) : m k = |x.a g i (order k) * x.b g j (order k)| := by
      simp [m,f,products,k.isLt]
    simp_rw [eq]
    exact Equiv.sum_comp order (fun k => |x.a g i k * x.b g j k|)
  have h := mag n
  rw [eqm] at h
  have r : (0 : ℝ) ≤ rel32 := (zpow_pos (by norm_num) _).le
  have b : (0 : ℝ) ≤ rel16 := (zpow_pos (by norm_num) _).le
  have gain : 0 ≤ (1+(rel32 : ℝ))^n - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right r))
  have eg := add_le_add (mul_le_mul_of_nonneg_left h gain)
    (le_refl ((n : ℝ)*(1+rel32)^n*floor32))
  unfold budget uniform
  rw [total a x order g i j width n full]
  exact add_le_add eg (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl eg) b) le_rfl)

-- A BitVec with exponent 255 cannot enter this finite-input theorem.
-- Decode both signed zeros to zero, and keep every subnormal.
def exponent (w : BitVec 16) := w.toNat/128%256
abbrev FiniteWord := { w : BitVec 16 // exponent w < 255 }

def bf (w : FiniteWord) : ℝ :=
  let exp := exponent w.val
  let frac : ℝ := (w.val.toNat % 128 : ℕ)
  let sign : ℝ := if w.val.toNat < 32768 then 1 else -1
  sign * (if exp = 0 then frac else 128+frac) * (2 : ℝ)^((max 1 exp : ℕ) - (134 : ℤ))

theorem edgeCases :
    bf ⟨0,by decide⟩ = 0 ∧ bf ⟨0x8000,by decide⟩ = 0 ∧
    bf ⟨1,by decide⟩ = (2 : ℝ)^(-133 : ℤ) ∧
    bf ⟨0x3f80,by decide⟩ = 1 ∧ bf ⟨0xc000,by decide⟩ = -2 ∧
    bf ⟨0x7f7f,by decide⟩ = 255 * (2 : ℝ)^(120 : ℤ) ∧
    ¬ exponent 0x7f80 < 255 ∧ ¬ exponent 0xffff < 255 := by
  norm_num [bf,exponent,BitVec.toNat_ofNat]

structure RawValues where
  a : ℕ → ℕ → ℕ → FiniteWord
  b : ℕ → ℕ → ℕ → FiniteWord
  old : ℕ → ℕ → ℕ → FiniteWord

def decode (u : RawValues) : Values where
  a := fun e r k => bf (u.a e r k)
  b := fun e c k => bf (u.b e c k)
  old := fun e r c => bf (u.old e r c)

theorem finiteEight {ws jobs} (done : Gfx.check ws a jobs = true)
    (u : RawValues) (active : i.val < valid a.shape g) :
    ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧ ∃ packet, Gfx.cell a mem g i j = some packet ∧
      ∀ perm : Equiv.Perm (Fin a.k),
      (let y := result a (decode u) perm 8 g i j packet
       let B := uniform a (decode u) g i j (16*a.shape.depth)
       |y - sm90 a (decode u) g i j| ≤ B ∧ |y - sm100 a (decode u) g i j| ≤ B) := by
  have exec := Gfx.certify done
  obtain ⟨mem,run,_,_,_,_,_,_,_,out⟩ := exec
  have cell := (out g i j g.isLt i.isLt j.isLt).1
  refine ⟨mem,run,Gfx.allSchedules run,_,cell,?_⟩
  intro perm
  obtain ⟨m,r,_,p,pk,e⟩ := eight a (decode u) perm g i j (Gfx.certify done) active
  rw [run] at r
  cases r
  rw [cell] at pk
  cases pk
  have h := domination a (decode u) perm g i j 8 (16*a.shape.depth)
    (by unfold Gfx.Input.k; omega)
  exact ⟨e.1.trans h,e.2.trans h⟩

-- A second interface for actual accumulator traces. The physical
-- permutation may vary per cell. The resulting bound is independent of it.
def traceBudget (rel tiny : ℝ) :=
  let D := ∑ k : Fin a.k, x.a g i k * x.b g j k
  let M := ∑ k : Fin a.k, |x.a g i k * x.b g j k|
  let E := growth (8*a.shape.depth) rel tiny M
  E + (rel16 * (|D| + E) + floor16)

def TraceBudget (ws : List Nat) (u : RawValues) : Prop :=
  ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧
    Gfx.cell a mem g i j = some (.dots (Gfx.location a g i (j/8*8)) a.k) ∧
    ∀ (perm : Equiv.Perm (Fin a.k)) (c : ℕ → ℝ) (rel tiny : ℝ),
      0 ≤ rel → 0 ≤ tiny →
      Trace (products a (decode u) perm g i j) c (8*a.shape.depth) rel tiny →
      ∀ y, |y - c (8*a.shape.depth)| ≤ rel16 * |c (8*a.shape.depth)| + floor16 →
      (let B := traceBudget a (decode u) g i j rel tiny
       |y - sm90 a (decode u) g i j| ≤ B ∧ |y - sm100 a (decode u) g i j| ≤ B)

theorem finiteTrace {ws jobs} (done : Gfx.check ws a jobs = true)
    (u : RawValues) (active : i.val < valid a.shape g) : TraceBudget a g i j ws u := by
  obtain ⟨mem,run,_,_,_,_,_,_,_,out⟩ := Gfx.certify done
  refine ⟨mem,run,Gfx.allSchedules run,?_,?_⟩
  · have hi := i.isLt
    have runs : ¬(i.val ≥ a.shape.m ∨ i.val/64 ≥ (valid a.shape g+63)/64) := by omega
    rw [(out g i j g.isLt i.isLt j.isLt).1]
    simp only [Gfx.expected,classify,ite_eq_right runs,ite_eq_left active]
  intro perm c rel tiny r t tr y store
  let v := decode u
  have full : 16*(8*a.shape.depth) = a.k := by unfold Gfx.Input.k; omega
  have mag : partialSum (fun l => |products a v perm g i j l|) 16 (8*a.shape.depth) =
      ∑ k : Fin a.k, |v.a g i k * v.b g j k| := by
    unfold partialSum
    rw [full,← Fin.sum_univ_eq_sum_range]
    have eq (k : Fin a.k) :
        products a v perm g i j k = v.a g i (perm k) * v.b g j (perm k) := by
      simp [products,k.isLt]
    simp_rw [eq]
    exact Equiv.sum_comp perm (fun k => |v.a g i k * v.b g j k|)
  obtain ⟨left,right⟩ := outputs a v perm g i j _ _ full active
  have h := traceCast (products a v perm g i j) c _ rel tiny r t tr y store
  dsimp only at h ⊢
  rw [mag,total a v perm g i j _ _ full] at h
  rw [left,right,and_self,total a v perm g i j _ _ full]
  exact h

#print axioms finiteTrace

-- Decode a finite FP32 word. BF16 is embedded by concatenating 16
-- zero low bits. Signed zeros coincide in the real-valued error bound.
def exp32 (w : ℕ) := w / 8388608 % 256
def mant32 (w : ℕ) := w % 8388608 + if exp32 w = 0 then 0 else 8388608
def unit32 (e : ℕ) : ℝ := 2 ^ ((max 1 e : ℕ) - (150 : ℤ))
def word32 (w : ℕ) := (if w < 2147483648 then (1:ℝ) else -1) *
    (mant32 w : ℝ) * unit32 (exp32 w)
def stored (w : ℕ) := epilogue w * 65536

-- Reject nonfinite inputs and values that round to a BF16 infinity,
-- including the midpoint that rounds up from the largest finite BF16.
def SafeCast (w : ℕ) := w < 4294967296 ∧ w%2147483648 < 0x7f7f8000

def aligned (w : ℕ) := mant32 (stored w) *
    (if max 1 (exp32 (stored w)) = max 1 (exp32 w) then 1 else 2)

theorem alignedBound {w} (ok : SafeCast w) :
    stored w < 4294967296 ∧ exp32 (stored w) < 255 ∧
    (stored w < 2147483648 ↔ w < 2147483648) ∧
    (max 1 (exp32 (stored w)) = max 1 (exp32 w) ∨
      max 1 (exp32 (stored w)) = max 1 (exp32 w) + 1) ∧
    aligned w ≤ mant32 w + 32768 ∧ mant32 w ≤ aligned w + 32768 := by
  unfold SafeCast at ok
  have close : stored w ≤ w + 32768 ∧ w ≤ stored w + 32768 := by
    unfold stored epilogue
    rw [Nat.mod_eq_of_lt (by omega : w + w/65536%2 + 32767 < 2^32)]
    omega
  have sign : (stored w < 2147483648 ↔ w < 2147483648) ∧
      (stored w)%2147483648 ≤ w%2147483648 + 32768 ∧
      w%2147483648 ≤ (stored w)%2147483648 + 32768 := by
    have top : stored w / 2147483648 = w / 2147483648 := by
      unfold stored epilogue
      rw [Nat.mod_eq_of_lt (by omega : w + w/65536%2 + 32767 < 2^32)]
      rcases (show w / 2147483648 = 0 ∨ w / 2147483648 = 1 by omega) with h|h <;> omega
    omega
  have splitWord (z : ℕ) : z%2147483648 = z%8388608 + 8388608 * exp32 z := by
    exact @Nat.mod_mul 8388608 256 z
  have b := splitWord w
  have a := splitWord (stored w)
  have lo : exp32 w ≤ exp32 (stored w) := by
    have m : w/8388608 ≤ stored w/8388608 := by
      unfold stored epilogue
      rw [Nat.mod_eq_of_lt (by omega : w + w/65536%2 + 32767 < 2^32)]
      have : w / 8388608 * 128 ≤ (w + w / 65536 % 2 + 32767) / 65536 := by omega
      omega
    have d (z : ℕ) : z/8388608 = exp32 z + 256*(z/2147483648) := by
      unfold exp32
      rw [show z/2147483648 = z/8388608/256 by rw [Nat.div_div_eq_div_mul]]
      exact (Nat.mod_add_div _ _).symm
    rw [d w,d (stored w)] at m
    omega
  have hi : exp32 (stored w) ≤ exp32 w + 1 := by omega
  have carry : exp32 w < exp32 (stored w) → stored w%8388608 = 0 := by
    intro bigger
    have multiple : stored w % 65536 = 0 := by simp [stored]
    have : stored w % 8388608 < 65536 := by omega
    rwa [← Nat.mod_mod_of_dvd _ (show 65536 ∣ 8388608 by decide), Nat.mod_eq_of_lt this] at multiple
  refine ⟨by omega,by omega,sign.1,by omega,?_⟩
  unfold aligned mant32
  split_ifs <;> omega

theorem storedBound {w} (ok : SafeCast w) :
    |word32 (stored w) - word32 w| ≤ rel16 * |word32 w| + floor16 := by
  obtain ⟨_,_,sgn,inc,up,down⟩ := alignedBound ok
  let u := unit32 (exp32 w)
  let sign : ℝ := if w < 2147483648 then 1 else -1
  have pos : 0 ≤ u := (zpow_pos (by norm_num) _).le
  have absSign : |sign| = 1 := by unfold sign; split <;> simp
  have eq : word32 (stored w) = sign * (aligned w : ℝ) * u := by
    unfold word32 aligned
    rw [if_congr sgn rfl rfl]
    change sign * _ * _ = _
    rcases inc with same|step
    · rw [ite_eq_left same]
      simp only [unit32,u,same,mul_one]
    · rw [ite_eq_right (by omega)]
      simp only [unit32,u,step,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      rw [show (↑(max 1 (exp32 w)) : ℤ) + 1 - 150 = ↑(max 1 (exp32 w)) - 150 + 1 by omega,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      ring
  have delta : |(aligned w : ℝ) - mant32 w| ≤ 32768 := by
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      exact_mod_cast down
    · rw [sub_le_iff_le_add']
      exact_mod_cast up
  rw [eq]
  change |sign * (aligned w : ℝ) * u - sign * (mant32 w : ℝ) * u| ≤
    rel16 * |sign * (mant32 w : ℝ) * u| + floor16
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,absSign,one_mul,abs_of_nonneg pos,
    abs_mul,abs_mul,absSign,one_mul,abs_of_nonneg pos,abs_of_nonneg (Nat.cast_nonneg (mant32 w) : (0:ℝ) ≤ _)]
  apply (mul_le_mul_of_nonneg_right delta pos).trans
  have rp : (0:ℝ) ≤ rel16 := (zpow_pos (by norm_num) _).le
  have fp : (0:ℝ) ≤ floor16 := (zpow_pos (by norm_num) _).le
  by_cases zero : exp32 w = 0
  · apply le_add_of_nonneg_of_le (mul_nonneg rp (mul_nonneg (Nat.cast_nonneg _) pos))
    norm_num [u,unit32,zero,floor16,FloatFormat.bf16,FloatFormat.emin,FloatFormat.p]
  · have lo : (8388608:ℝ) ≤ mant32 w := by
      exact_mod_cast (show 8388608 ≤ mant32 w by simp [mant32,zero])
    apply le_add_of_le_of_nonneg _ fp
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pos
    exact le_trans (by norm_num [rel16,FloatFormat.bf16,FloatFormat.p] :
      (32768:ℝ) ≤ rel16 * 8388608) (mul_le_mul_of_nonneg_left lo rp)

#print axioms storedBound

-- The same 4x4 groups used by Gfx.fragment. The inverse puts the
-- low and high slab (k mod 32 = 0 or 4) in consecutive MMACs.
def inverseSlot (t : ℕ) := 32*(t/32) + 16*(t%8/4) + 4*(t%32/8) + t%4

set_option maxHeartbeats 2400000 in
theorem localOrder : ∀ t : Fin 128,
    logicalK t < 128 ∧ inverseSlot t < 128 ∧
    inverseSlot (logicalK t) = t ∧ logicalK (inverseSlot t) = t := by decide +kernel

def permute (f : ℕ → ℕ) (h : ∀ t : Fin 128, f t < 128) (t : Fin a.k) : Fin a.k :=
  ⟨128*(t.val/128) + f (t.val%128), by
    have bd := h ⟨t.val%128,by omega⟩
    have ht := t.isLt
    simp only at bd
    unfold Gfx.Input.k at *
    omega⟩

theorem back {f g : ℕ → ℕ} (hf : ∀ t : Fin 128, f t < 128) (hg : ∀ t : Fin 128, g t < 128)
    (inv : ∀ t : Fin 128, g (f t) = t) (t : Fin a.k) :
    permute a g hg (permute a f hf t) = t := by
  have bd := hf ⟨t.val%128,by omega⟩
  have eq := inv ⟨t.val%128,by omega⟩
  simp only at bd eq
  apply Fin.ext
  simp only [permute,Nat.mul_add_mod,Nat.mod_eq_of_lt bd,eq]
  omega

def machineOrder : Equiv.Perm (Fin a.k) where
  toFun := permute a logicalK (fun i => (localOrder i).1)
  invFun := permute a inverseSlot (fun i => (localOrder i).2.1)
  left_inv := back a _ _ (fun i => (localOrder i).2.2.1)
  right_inv := back a _ _ (fun i => (localOrder i).2.2.2)

theorem physicalSlot (k t : ℕ) (hk : k%32 = 0 ∨ k%32 = 4)
    (ht : t < 16) (bound : Gfx.ordinal k + t < a.k) :
    (machineOrder a ⟨Gfx.ordinal k+t,bound⟩).val = k + 8*(t/4) + t%4 := by
  obtain ⟨slot,small⟩ := Gfx.appended k t hk ht
  have eq : (Gfx.ordinal k+t)/128 = Gfx.ordinal k/128 ∧
      (Gfx.ordinal k+t)%128 = Gfx.ordinal k%128+t := by omega
  change 128*((Gfx.ordinal k+t)/128) + logicalK ((Gfx.ordinal k+t)%128) = _
  rw [eq.1,eq.2,slot]

#print axioms physicalSlot

-- Numeric endpoint for the actual epilogue. Supply raw accumulator
-- snapshots, not an already rounded result or an error on that result.
def WordBudget (ws : List Nat) (u : RawValues) : Prop :=
  ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧
    Gfx.cell a mem g i j = some (.dots (Gfx.location a g i (j/8*8)) a.k) ∧
    ∀ (acc : ℕ → BitVec 32) (rel tiny : ℝ),
      0 ≤ rel → 0 ≤ tiny →
      (∀ k ≤ 8*a.shape.depth, exp32 (acc k).toNat < 255) →
      Trace (products a (decode u) (machineOrder a) g i j)
        (fun k => word32 (acc k).toNat) (8*a.shape.depth) rel tiny →
      (let w := (acc (8*a.shape.depth)).toNat
       let y := word32 (stored w)
       let B := traceBudget a (decode u) g i j rel tiny
       SafeCast w → epilogue w < 65536 ∧ exp32 (stored w) < 255 ∧
       |y - sm90 a (decode u) g i j| ≤ B ∧ |y - sm100 a (decode u) g i j| ≤ B)

theorem finiteWord {ws jobs} (done : Gfx.check ws a jobs = true)
    (u : RawValues) (active : i.val < valid a.shape g) : WordBudget a g i j ws u := by
  obtain ⟨m,run,sched,cell,h⟩ := finiteTrace a g i j done u active
  refine ⟨m,run,sched,cell,?_⟩
  intro acc rel tiny r t _finite tr w y B safe
  obtain ⟨lt,exp,_⟩ := alignedBound safe
  unfold stored at lt
  exact ⟨by omega,exp,h (machineOrder a) _ rel tiny r t tr y (storedBound safe)⟩

#print axioms finiteWord

-- Use the physical permutation and discharge the full-instruction
-- residual condition from bounded individual alignment perturbations.
def AlignmentBudget (ws : List Nat) (u : RawValues) : Prop :=
  ∃ mem, Gfx.launch ws a = .ok mem ∧ Gfx.scheduled ws a mem ∧
    Gfx.cell a mem g i j = some (.dots (Gfx.location a g i (j/8*8)) a.k) ∧
    ∀ (acc : ℕ → BitVec 32) (eps : ℝ),
      0 ≤ eps →
      (∀ k ≤ 8*a.shape.depth, exp32 (acc k).toNat < 255) →
      Alignment.Run (products a (decode u) (machineOrder a) g i j)
        (fun k => word32 (acc k).toNat) (8*a.shape.depth) eps →
      (let w := (acc (8*a.shape.depth)).toNat
       let y := word32 (stored w)
       let B := traceBudget a (decode u) g i j (Alignment.rel eps) (Alignment.floor eps)
       SafeCast w → epilogue w < 65536 ∧ exp32 (stored w) < 255 ∧
       |y - sm90 a (decode u) g i j| ≤ B ∧ |y - sm100 a (decode u) g i j| ≤ B)

theorem finiteAligned {ws jobs} (done : Gfx.check ws a jobs = true)
    (u : RawValues) (active : i.val < valid a.shape g) :
    AlignmentBudget a g i j ws u := by
  obtain ⟨m,run,sched,cell,h⟩ := finiteWord a g i j done u active
  refine ⟨m,run,sched,cell,?_⟩
  intro acc eps ne finite observed
  obtain ⟨_,r,t⟩ := Alignment.nonneg ne
  exact h acc _ _ r t finite (Alignment.trace _ ne observed)

#print axioms finiteAligned


end Hcu.Masked.Packet
end
#print axioms Hcu.Masked.Packet.decodedError
#print axioms Hcu.Masked.Packet.eight
#print axioms Hcu.Masked.Packet.inactive
#print axioms Hcu.Masked.Packet.finiteEight
#print axioms Hcu.Masked.Packet.edgeCases
