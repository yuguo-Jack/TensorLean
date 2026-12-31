import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Floor
import Reconstruct.Numerics.Fold
import Reconstruct.Numerics.StandardModel
import Spec.Numerics.FloatFormat

/-!
Conditional numerical bridge. No PTX fusedDotAdd implementation, no
assumption of 25 internal bits. Each step is the HCU grouping actually
being justified. The output premise excludes overflow and nonfinite data.
-/
namespace Hcu.Accumulation
open Spec.Numerics

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

def growth (n : ℕ) (rel absFloor scale : K) : K :=
  ((1+rel)^n - 1)*scale + n*(1+rel)^n*absFloor

theorem rounded (n : ℕ) (reference observed magnitudes : ℕ → K)
    (rel absFloor out : K) (rel0 : 0 ≤ rel) (abs0 : 0 ≤ absFloor)
    (init : reference 0 = 0) (acc : observed 0 = 0)
    (terms : ∀ k < n, |reference (k+1) - reference k| ≤ magnitudes k)
    (localBound : ∀ k < n, |observed (k+1) - (observed k + (reference (k+1) - reference k))| ≤
      rel * (|observed k| + magnitudes k) + absFloor)
    (write : out = FloatFormat.bf16.round (observed n)) :
    |out - reference n| ≤
      (2 ^ (-(FloatFormat.bf16.p : ℤ)) * |observed n| +
       2 ^ (FloatFormat.bf16.emin - FloatFormat.bf16.p)) +
      growth n rel absFloor (∑ k ∈ Finset.range n, magnitudes k) := by
  have fold := ErrorBound.sumFold_error n reference observed magnitudes 0 0 rel absFloor
    rel0 abs0 (by simp [init,acc]) (by simp [init]) terms localBound
  have cast := ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin (observed n)
  refine le_trans (abs_sub_le out (observed n) (reference n)) (add_le_add ?_ ?_)
  · rw [write]
    exact cast
  · simpa only [growth,mul_zero,zero_add] using fold

-- The inputs to this model are already decoded. Each block contributes
-- its exact dot to C, followed by one fp32 rounding, and the final store
-- rounds once to bf16. Instantiating width = 8 tests the 8+8 hypothesis.
noncomputable section
open Finset

def group (f : ℕ → K) (width k : ℕ) := ∑ i ∈ range width, f (width*k+i)

def partialSum (f : ℕ → K) (width k : ℕ) := ∑ i ∈ range (width*k), f i

def grouped (f : ℕ → K) (width : ℕ) : ℕ → K
  | 0 => 0
  | k+1 => FloatFormat.fp32.round (grouped f width k + group f width k)

def rel32 : K := 2 ^ (-(FloatFormat.fp32.p : ℤ))
def floor32 : K := 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p)
def rel16 : K := 2 ^ (-(FloatFormat.bf16.p : ℤ))
def floor16 : K := 2 ^ (FloatFormat.bf16.emin - FloatFormat.bf16.p)

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem partialSum_step (f : ℕ → K) (width k : ℕ) :
    partialSum f width (k+1) - partialSum f width k = group f width k := by
  unfold partialSum group
  rw [Nat.mul_succ, sum_range_add,add_sub_cancel_left]

-- All terms on the RHS use only input values and the grouping, so no
-- observed device partial sums or user-provided per-step bounds are needed.
theorem groupedError (f : ℕ → K) (width n : ℕ) :
    let S := ∑ k ∈ range n, |group f width k|
    let E := growth n rel32 floor32 S
    let exact := partialSum f width n
    |FloatFormat.bf16.round (grouped f width n) - exact| ≤
      E + (rel16 * (|exact| + E) + floor16) := by
  intro S E exact
  have rel : (0 : K) ≤ rel32 := (zpow_pos (by norm_num) _).le
  have floor : (0 : K) ≤ floor32 := (zpow_pos (by norm_num) _).le
  have step (k : ℕ) (_hk : k < n) :
      |grouped f width (k+1) -
        (grouped f width k + (partialSum f width (k+1) - partialSum f width k))| ≤
      rel32 * (|grouped f width k| + |group f width k|) + floor32 := by
    rw [partialSum_step, grouped]
    exact (ErrorBound.abs_roundTo_sub_le FloatFormat.fp32.p FloatFormat.fp32.emin _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) rel) le_rfl)
  have zero : partialSum f width 0 = 0 := by simp [partialSum]
  have fold := ErrorBound.sumFold_error n (partialSum f width) (grouped f width)
      (fun k => |group f width k|) 0 0 rel32 floor32 rel floor
      (by simp [zero,grouped]) (by simp [zero]) (by intro k _; rw [partialSum_step]) step
  have err : |grouped f width n - exact| ≤ E := by
    simpa only [E,S,exact,growth,mul_zero,zero_add] using fold
  have sz : |grouped f width n| ≤ |exact| + E := by
    have tr := abs_add_le exact (grouped f width n - exact)
    rw [add_sub_cancel] at tr
    exact tr.trans (add_le_add le_rfl err)
  have cast := ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin
    (grouped f width n)
  have r : (0 : K) ≤ rel16 := (zpow_pos (by norm_num) _).le
  rw [add_comm E]
  exact (abs_sub_le _ (grouped f width n) _).trans (add_le_add
    (cast.trans (add_le_add (mul_le_mul_of_nonneg_left sz r) le_rfl)) err)

-- One abstract step is now an entire instruction. The bound includes
-- |C| and every |A*B| individually, even if their sum cancels. No choice
-- of internal reduction tree, sticky bits or guard width is baked in.
def Trace (f c : ℕ → K) (n : ℕ) (rel tiny : K) : Prop :=
  c 0 = 0 ∧ ∀ k < n,
    |c (k+1) - (c k + group f 16 k)| ≤
      rel * (|c k| + group (fun i => |f i|) 16 k) + tiny

theorem traceCast (f c : ℕ → K) (n : ℕ) (rel tiny : K)
    (r : 0 ≤ rel) (t : 0 ≤ tiny) (run : Trace f c n rel tiny)
    (y : K) (store : |y - c n| ≤ rel16 * |c n| + floor16) :
    let S := partialSum (fun i => |f i|) 16 n
    let E := growth n rel tiny S
    let exact := partialSum f 16 n
    |y - exact| ≤
      E + (rel16 * (|exact| + E) + floor16) := by
  intro S E exact
  let m := fun i => |f i|
  have mags (k : ℕ) (_ : k < n) :
      |partialSum f 16 (k+1) - partialSum f 16 k| ≤ group m 16 k := by
    rw [partialSum_step]
    exact Finset.abs_sum_le_sum_abs _ _
  have steps (k : ℕ) (hk : k < n) :
      |c (k+1) - (c k + (partialSum f 16 (k+1) - partialSum f 16 k))| ≤
      rel * (|c k| + group m 16 k) + tiny := by
    rw [partialSum_step]
    exact run.2 k hk
  have sum (a : ℕ) : ∑ k ∈ range a, group m 16 k = partialSum m 16 a := by
    induction a with
    | zero => simp [partialSum]
    | succ k ih =>
      rw [sum_range_succ,ih,← partialSum_step,add_comm,sub_add_cancel]
  have fold := ErrorBound.sumFold_error n (partialSum f 16) c (group m 16)
    0 0 rel tiny r t (by simp [partialSum,run.1]) (by simp [partialSum]) mags steps
  rw [sum] at fold
  have err : |c n - exact| ≤ E := by
    simpa only [E,S,exact,m,growth,mul_zero,zero_add] using fold
  have sz : |c n| ≤ |exact| + E := by
    have tr := abs_add_le exact (c n - exact)
    rw [add_sub_cancel] at tr
    exact tr.trans (add_le_add le_rfl err)
  have b : (0 : K) ≤ rel16 := (zpow_pos (by norm_num) _).le
  rw [add_comm E]
  exact (abs_sub_le _ (c n) _).trans (add_le_add
    (store.trans (add_le_add (mul_le_mul_of_nonneg_left sz b) le_rfl)) err)

theorem traceError (f c : ℕ → K) (n : ℕ) (rel tiny : K)
    (r : 0 ≤ rel) (t : 0 ≤ tiny) (run : Trace f c n rel tiny) :
    let S := partialSum (fun i => |f i|) 16 n
    let E := growth n rel tiny S
    let exact := partialSum f 16 n
    |FloatFormat.bf16.round (c n) - exact| ≤
      E + (rel16 * (|exact| + E) + floor16) :=
  traceCast f c n rel tiny r t run _
    (ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin (c n))

#print axioms traceError

-- Column 8 of the archived cancellation experiment. Physical product
-- slots 0, 1 and 8 map to logical positions 0, 1 and 16.
def witness (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then 1 / 16777216 else if i = 8 then -1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem distinguish :
    FloatFormat.bf16.round (grouped witness 8 2) = 0 ∧
    FloatFormat.bf16.round (grouped witness 16 1) = 1 / 16777216 := by
  decide +kernel

-- Probe row 5592, zero based. The last term is the product of two
-- normal BF16 values. The observed FP32 word 0x27800000 is 2^(-48).
-- Only the prediction and inequality are logical facts here.
def residual (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then -1 else
  if i = 2 then (1 / 16777216) * (1 / 33554432) else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lostBit :
    grouped residual 8 2 = 1 / 562949953421312 ∧
    grouped residual 8 2 ≠ 1 / 281474976710656 := by
  decide +kernel

#print axioms lostBit
#print axioms distinguish
end

#print axioms groupedError
#print axioms rounded
-- The alignment disturbances are separate for each product, for C
-- and for the last carry/sticky correction. They can have either sign.
-- This is a sufficient condition. No particular hidden adder is asserted.
noncomputable section
namespace Alignment
open Finset
variable (f : ℕ → ℝ)

def mass (k : ℕ) := group (fun i => |f i|) 8 k
def rate (u : ℝ) := (rel32 : ℝ) + (1+rel32)*(10*u)
def rel (u : ℝ) := rate u + rate u*(1+rate u)
def floor (u : ℝ) := floor32 + (1+rate u)*floor32

def Half (k : ℕ) (u x y : ℝ) :=
  let lim := u*(|x| + mass f k)
  ∃ (d : ℕ → ℝ) (seed tail : ℝ), (∀ t < 8, |d t| ≤ lim) ∧
    |seed| ≤ lim ∧ |tail| ≤ lim ∧
    y = FloatFormat.fp32.round (x+seed+(∑ t ∈ range 8, (f (8*k+t)+d t))+tail)

-- A scalar residual from the replay checker suffices. Distributing
-- it over ten slots is an existence proof, not a hardware observation.
theorem witness {k : ℕ} {u x y e : ℝ}
    (h : |e| ≤ 10 * (u*(|x|+mass f k)))
    (v : y = FloatFormat.fp32.round (x+group f 8 k+e)) :
    Half f k u x y := by
  have b : |e/10| ≤ u*(|x|+mass f k) := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<10), div_le_iff₀ (by norm_num),mul_comm]
    exact h
  refine ⟨fun _ => e/10,e/10,e/10,fun _ _ => b,b,b,?_⟩
  rw [v,sum_add_distrib]
  congr 1
  simp [group]
  ring

def Run (c : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  c 0 = 0 ∧ ∀ k < n, ∃ v : ℝ,
    Half f (2*k) u (c k) v ∧ Half f (2*k+1) u v (c (k+1))

theorem nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ rate u ∧ 0 ≤ rel u ∧ 0 ≤ floor u := by
  have r : (0:ℝ) ≤ rel32 := (zpow_pos (by norm_num) _).le
  have b : (0:ℝ) ≤ floor32 := (zpow_pos (by norm_num) _).le
  have a : 0 ≤ rate u := add_nonneg r
    (mul_nonneg (add_nonneg zero_le_one r) (mul_nonneg (by norm_num) hu))
  exact ⟨a,add_nonneg a (mul_nonneg a (add_nonneg zero_le_one a)),
    add_nonneg b (mul_nonneg (add_nonneg zero_le_one a) b)⟩

theorem part {k : ℕ} {u x y : ℝ} (h : Half f k u x y) :
    |y - (x+group f 8 k)| ≤ rate u*(|x|+mass f k)+floor32 := by
  obtain ⟨d,s,t,hd,hs,ht,rfl⟩ := h
  let M := |x| + mass f k
  let z := x+s+(∑ j ∈ range 8, (f (8*k+j)+d j))+t
  have ed : |∑ j ∈ range 8, d j| ≤ (8:ℝ)*(u*M) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_sum (s := range 8) (fun j hj => hd j (mem_range.mp hj))
    simpa [M] using this
  have err : |z-(x+group f 8 k)| ≤ 10*u*M := by
    have e : z-(x+group f 8 k) = s+(∑ j ∈ range 8, d j)+t := by
      unfold z group
      rw [sum_add_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hs ed)) ht).trans ?_)
    dsimp [M]
    exact le_of_eq (by ring)
  have sz : |z| ≤ M+10*u*M := by
    have v : |x+group f 8 k| ≤ M :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    have e := abs_add_le (x+group f 8 k) (z-(x+group f 8 k))
    rw [add_sub_cancel] at e
    exact e.trans (add_le_add v err)
  have cast := ErrorBound.abs_roundTo_sub_le FloatFormat.fp32.p FloatFormat.fp32.emin z
  have r : (0:ℝ) ≤ rel32 := (zpow_pos (by norm_num) _).le
  refine (abs_sub_le _ z _).trans ((add_le_add (cast.trans
    (add_le_add (mul_le_mul_of_nonneg_left sz r) le_rfl)) err).trans ?_)
  change rel32*(M+10*u*M)+floor32+10*u*M ≤ rate u*M+floor32
  exact le_of_eq (by unfold rate; ring)

theorem halves (k : ℕ) :
    group f 16 k = group f 8 (2*k) + group f 8 (2*k+1) := by
  unfold group
  rw [show 16 = 8+8 from rfl, sum_range_add]
  simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.reduceMul, Nat.reduceAdd,
    ← Nat.add_assoc]

theorem trace {c : ℕ → ℝ} {n u} (hu : 0 ≤ u) (run : Run f c n u) :
    Trace f c n (rel u) (floor u) := by
  refine ⟨run.1,?_⟩
  intro k hk
  obtain ⟨v,a,b⟩ := run.2 k hk
  have h := part f a
  have l := part f b
  have r := (nonneg hu).1
  let M := |c k| + mass f (2*k) + mass f (2*k+1)
  have z : 0 ≤ mass f (2*k+1) := by
    unfold mass group
    exact sum_nonneg (fun _ _ => abs_nonneg _)
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right z) r) le_rfl)
  have mag : |v| + mass f (2*k+1) ≤ M + (rate u*M+floor32) := by
    have e := abs_add_le (c k + group f 8 (2*k)) (v-(c k+group f 8 (2*k)))
    rw [add_sub_cancel] at e
    have aux : |c k + group f 8 (2*k)| ≤ |c k| + mass f (2*k) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    exact (add_le_add_left (e.trans (add_le_add aux h')) _).trans
      (le_of_eq (by unfold M; ring))
  have h'' := l.trans (add_le_add (mul_le_mul_of_nonneg_left mag r) le_rfl)
  rw [halves,halves,← add_assoc]
  refine (abs_sub_le _ (v+group f 8 (2*k+1)) _).trans ?_
  rw [add_sub_add_right_eq_sub]
  refine (add_le_add h'' h').trans ?_
  change rate u*(M+(rate u*M+floor32))+floor32+(rate u*M+floor32) ≤
    rel u*(|c k|+(mass f (2*k)+mass f (2*k+1)))+floor u
  exact le_of_eq (by unfold M rel floor; ring)

end Alignment
end
#print axioms Alignment.witness
#print axioms Alignment.trace
end Hcu.Accumulation
