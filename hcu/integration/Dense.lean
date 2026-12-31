import Hcu.Check.StoreJoin
import Hcu.Check.ReductionInput
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

-- Insert Attention.lean here.
noncomputable section
namespace Hcu.Attention.Fold
open Output Finset Spec

-- A trace records the actual decoded register numbers at each invocation.
-- The device operation may depend on rounding, inputs and dynamic visit.
structure Device where
  -- Indexed by the dynamic MMAC number, PC, source VGPR pair and slot.
  read : ℕ → ℕ → ℕ → ℕ → ℝ
  mac : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  shift : ℝ → ℝ
  store : ℝ → ℝ

structure Ideal where
  term : Fin 128 → ℝ
  high : ℝ
  low : ℝ
  shift : ℝ
  gain : ℝ

def group (f : ℕ → ℝ) (i : ℕ) := ∑ t ∈ range 16, f (16*i+t)
def atRow (f : Fin 128 → ℝ) (i : ℕ) := if h : i < 128 then f ⟨i,h⟩ else 0

-- Buffer generations arrive in descending order of half tiles, but
-- MMACs within each generation consume ascending groups of sixteen.
def inc (q : Ideal) (i : ℕ) :=
  if i < 4 then q.high * group (atRow q.term) (4+i)
  else q.low * group (atRow q.term) (i-4)

def refMac (q : Ideal) (i _ _ _ : ℕ) (v : ℝ) := v + inc q i

def shift (o : Port) (q : Ideal) := if o = .out then q.shift else 1

def reference (o : Port) (pc : ℕ) (q : Ideal) :=
  q.gain * History.eval (refMac q) (q.shift * ·) (History.schedule o pc) 0 0

theorem four (f : ℕ → ℝ) (n : ℕ) :
    group f n + group f (n+1) + group f (n+2) + group f (n+3) =
      ∑ j ∈ range 64, f (16*n+j) := by
  rw [show 64 = 48+16 from rfl,sum_range_add,
    show 48 = 32+16 from rfl,sum_range_add,
    show 32 = 16+16 from rfl,sum_range_add]
  simp only [group,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]

set_option maxRecDepth 8192 in
theorem order (o : Port) (pc : ℕ) (q : Ideal) :
    reference o pc q =
      q.gain * (shift o q * q.high * (∑ j ∈ range 64, atRow q.term (64+j)) +
        q.low * (∑ j ∈ range 64, atRow q.term j)) := by
  have a := four (atRow q.term) 4
  have b := four (atRow q.term) 0
  simp only [Nat.zero_add,Nat.mul_zero,Nat.reduceMul,Nat.reduceAdd] at a b
  unfold reference shift
  rw [History.splitAt,← a,← b]
  split
  · change q.gain * (q.shift * (0 + inc q 0 + inc q 1 + inc q 2 + inc q 3) +
      inc q 4 + inc q 5 + inc q 6 + inc q 7) = _
    simp only [inc,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceAdd]
    ring
  · change q.gain * (0 + inc q 0 + inc q 1 + inc q 2 + inc q 3 +
      inc q 4 + inc q 5 + inc q 6 + inc q 7) = _
    simp only [inc,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceAdd]
    ring

theorem restore (o : Port) (pc : ℕ) (q : Ideal)
    (aligned : shift o q * q.high = q.low) :
    reference o pc q = (q.gain*q.low) * ∑ j, q.term j := by
  rw [order,aligned,Finset.sum_fin_eq_sum_range]
  change _ = _ * ∑ i ∈ range (64+64), atRow q.term i
  rw [sum_range_add]
  ring

-- Cost is accumulated at the *actual* input to each operation. It does
-- not require a uniform error bound on all possible accumulator states.
structure State where
  value : ℝ
  cost : ℝ

def step (m : Device) (q : Ideal) (i pc l r : ℕ) (x : State) : State :=
  let y := m.mac i pc l r x.value
  ⟨y, x.cost + |y - (x.value + inc q i)|⟩

def scale (m : Device) (q : Ideal) (x : State) : State :=
  ⟨m.shift x.value, |q.shift| * x.cost + |m.shift x.value - q.shift*x.value|⟩

theorem propagate (y a b bound : ℝ) (h : |a-b| ≤ bound) :
    |y-b| ≤ bound + |y-a| := by
  calc
    _ = |(a-b)+(y-a)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left h _)

theorem tracked (m : Device) (q : Ideal) (xs : History.Chain)
    (i : ℕ) (x : State) (v : ℝ) (h : |x.value-v| ≤ x.cost) :
    let y := History.eval (step m q) (scale m q) xs i x
    y.value = History.eval m.mac m.shift xs i x.value ∧
    |y.value - History.eval (refMac q) (q.shift * ·) xs i v| ≤ y.cost := by
  induction xs generalizing i x v with
  | nil => exact ⟨rfl,h⟩
  | cons op xs ih =>
    cases op with
    | mac pc l r =>
      apply ih (i+1) (step m q i pc l r x) (v+inc q i)
      exact propagate _ (x.value+inc q i) _ x.cost (by rw [add_sub_add_right_eq_sub]; exact h)
    | rescale =>
      apply ih i (scale m q x) (q.shift*v)
      apply propagate _ (q.shift*x.value)
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def budget (m : Device) (q : Ideal) (xs : History.Chain) :=
  let y := History.eval (step m q) (scale m q) xs 0 ⟨0,0⟩
  |q.gain| * y.cost + |m.store y.value - q.gain*y.value|

def result (m : Device) (xs : History.Chain) :=
  m.store (History.eval m.mac m.shift xs 0 0)

theorem error (o : Port) (pc : ℕ) (m : Device) (q : Ideal) :
    let xs := History.schedule o pc
    |result m xs - reference o pc q| ≤ budget m q xs := by
  intro xs
  obtain ⟨e,h⟩ := tracked m q xs 0 ⟨0,0⟩ 0 (by simp)
  unfold result budget reference
  dsimp only at e ⊢
  rw [← e]
  apply propagate _ (q.gain * _)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

-- Separate operand formation from the rounding incurred by the MMAC.
-- All sixteen operands refer to the current dynamic issue, including
-- a second visit to a reused backward instruction.
def idealProduct (q : Ideal) (i t : ℕ) :=
  (if i < 4 then q.high else q.low) * atRow q.term (ReductionInput.index i t)

theorem products (q : Ideal) (i : ℕ) :
    inc q i = ∑ t ∈ range 16, idealProduct q i t := by
  by_cases hi : i < 4 <;>
    simp only [inc,idealProduct,ReductionInput.index,hi,↓reduceIte,group,Finset.mul_sum]

structure Limits where
  operand : ℕ → ℕ → ℝ
  mac : ℕ → ℝ
  rescale : ℝ
  store : ℝ

def allowance (b : Limits) (i : ℕ) := (∑ t ∈ range 16, b.operand i t) + b.mac i

def Local (q : Ideal) (b : Limits) (i : ℕ) (x y : ℝ) (l r : ℕ → ℝ) :=
  (∀ t < 16, |l t * r t - idealProduct q i t| ≤ b.operand i t) ∧
    |y - (x + ∑ t ∈ range 16, l t * r t)| ≤ b.mac i

theorem charge {q b i x y l r} (h : Local q b i x y l r) :
    |y - (x + inc q i)| ≤ allowance b i := by
  obtain ⟨p,m⟩ := h
  unfold allowance
  refine (propagate _ (x + ∑ t ∈ range 16, l t * r t) _ _ ?_).trans (add_le_add_right m _)
  rw [add_sub_add_left_eq_sub,products,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => p t (mem_range.mp ht))

-- Only local bounds at the actual accumulator values are required.
def Within (m : Device) (q : Ideal) (b : Limits) : History.Chain → ℕ → ℝ → Prop
  | [],_,a => |m.store a - q.gain*a| ≤ b.store
  | .mac pc l r :: xs,i,a =>
    Local q b i a (m.mac i pc l r a) (m.read i pc l) (m.read i pc r) ∧
      Within m q b xs (i+1) (m.mac i pc l r a)
  | .rescale :: xs,i,a =>
    |m.shift a - q.shift*a| ≤ b.rescale ∧ Within m q b xs i (m.shift a)

def predict (q : Ideal) (b : Limits) (xs : History.Chain) (i : ℕ) (v : ℝ) :=
  |q.gain| * History.eval (fun j _ _ _ a => a+allowance b j)
    (fun a => |q.shift| * a+b.rescale) xs i v + b.store

theorem limit (m : Device) (q : Ideal) (b : Limits) (xs : History.Chain)
    (i : ℕ) (x : State) (v : ℝ) (start : x.cost ≤ v)
    (ok : Within m q b xs i x.value) :
    let y := History.eval (step m q) (scale m q) xs i x
    |q.gain| * y.cost + |m.store y.value - q.gain*y.value| ≤ predict q b xs i v := by
  induction xs generalizing i x v with
  | nil => exact add_le_add (mul_le_mul_of_nonneg_left start (abs_nonneg _)) ok
  | cons op xs ih =>
    cases op with
    | mac pc l r =>
      rw [Within] at ok
      exact ih (i+1) (step m q i pc l r x) (v+allowance b i)
        (add_le_add start (charge ok.1)) ok.2
    | rescale =>
      rw [Within] at ok
      exact ih i (scale m q x) (|q.shift| * v+b.rescale)
        (add_le_add (mul_le_mul_of_nonneg_left start (abs_nonneg _)) ok.1) ok.2

-- A witness is an actual occurrence of the packed store with provenance
-- for both halves, not just a count of MMAC opcodes in a disassembly.
def Bound (c : Raw.Code) (p : Dense.Program) (o : Port) (row head col : ℕ)
    (q : Ideal) (target : ℝ) : Prop :=
  let s := canonical o row head col
  ∀ choices, ∃ g f, ∃ hit : Address.Hit, ∃ t, ∃ xs : History.Chain,
    Sync.graph c = some g ∧
    Entry.run c p g (kind o) choices Entry.fuel (Entry.start (kind o) s.x) = some t ∧
    t.saved = some f ∧ Operands.Complete (kind o) t.sources ∧ Fetch.Complete (kind o) t.fetch ∧
    ReductionInput.Reads o s col t.fetch ∧
    (hit.pc,Entry.expected o s.ver s.j) ∈ t.log ∧
    t.log.countP (fun z => z.1 == hit.pc) = 1 ∧
    (∀ (base : Port → ℕ) (other : ℕ → ℕ), base o + 32768 ≤ 2^64 →
      StoreJoin.address c hit (Entry.env f base s other) s.b = base o + lin row head col ∧
      lin row head col + 2 ≤ 32768) ∧
    xs = History.schedule o (Entry.firstPC o s.ver s.j+s.b) ∧
    xs.map Lanes.pcOf = Lanes.expectedPCs o s.ver s.j s.b ∧
    (∀ m, |result m xs - target| ≤ budget m q xs) ∧
    (∀ m b, Within m q b xs 0 0 → |result m xs - target| ≤ predict q b xs 0 0)

theorem bind {c p o rs events} (ok : StoreJoin.Checked c p (kind o) rs events)
    (row : Fin 128) (head : Fin 2) (col : Fin 64) (q : Ideal) (target : ℝ)
    (eq : ∀ pc, reference o pc q = target) : Bound c p o row head col q target := by
  unfold Bound
  intro s choices
  obtain ⟨g,hs,f,stores,hit,r,graph,_,_,_,_,_,_,reach,route,imm,_,_,_,addr⟩ :=
    ok.2.2.2.2 o rfl row head col row.isLt head.isLt col.isLt choices (fun _ => false)
  obtain ⟨t,run,saved,_,mem,once,ops,fetch,_⟩ := reach
  rw [imm,Nat.mul_div_cancel_left _ (by decide : 0 < 16)] at mem
  let pc := Entry.firstPC o s.ver s.j+s.b
  refine ⟨g,f,hit,t,History.schedule o pc,graph,run,saved,ops,fetch,
    ReductionInput.reads route head.isLt fetch,mem,once,addr,rfl,route.2.2.2.1,?_,?_⟩
  · intro m
    rw [← eq pc]
    exact error o pc m q
  · intro m b h
    rw [← eq pc]
    exact (error o pc m q).trans
      (limit m q b _ 0 ⟨0,0⟩ 0 le_rfl h)

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

abbrev len (_ : Fin 1) := 128
abbrev Fwd := BatchAttn ℝ 1 2 1 64 len len
abbrev Bwd := flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ 1 2 1 64 128 1 len len

def z (a : Fwd) (r : Fin 128) (h : Fin 2) : Tensor (WithBot ℝ) [128] :=
  fun j => if !(visible (a.problem 0) h r j) then ⊥ else ↑(scores (a.problem 0) h r j)

def fw (a : Fwd) (r : Fin 128) (h : Fin 2) (d : Fin 64) (first last : ℝ) : Ideal :=
  let w := fun j => weight (z a r h j)
  ⟨fun j => w j * Tensor.repeat_interleave (a.problem 0).v 1 h j d,
    Real.exp (-first), Real.exp (-last), Real.exp (first-last),
    ((∑ j, w j) * Real.exp (-last))⁻¹⟩

def Forward (c : Raw.Code) (p : Dense.Program) : Prop :=
  ∀ (a : Fwd) (r : Fin 128) (h : Fin 2) (d : Fin 64) (first last : ℝ),
    Bound c p .out r h d (fw a r h d first last)
      (((flash_fwd_kernel_spec 1 2 1 64 len len).f_math () a).o 0 r h d)

theorem forward {c p rs ev} (ok : StoreJoin.Checked c p 0 rs ev) :
    Forward c p := by
  intro a r h d first last
  apply bind ok r h d
  intro pc
  have aligned : shift .out (fw a r h d first last) * (fw a r h d first last).high =
      (fw a r h d first last).low := by
    change Real.exp (first-last) * Real.exp (-first) = Real.exp (-last)
    rw [← Real.exp_add, show first-last + -first = -last by ring]
  rw [restore _ _ _ aligned]
  let v := fun j => Tensor.repeat_interleave (a.problem 0).v 1 h j d
  change _ = ∑ j, (Tensor.softmax (z a r h) : Tensor ℝ [128]) j * v j
  rw [upstream]
  dsimp only [fw]
  have aux (u v e : ℝ) (he : 0 < e) : (u*e)⁻¹ * e * v = v/u := by
    rw [mul_inv, mul_assoc u⁻¹, inv_mul_cancel₀ he.ne', mul_one,div_eq_inv_mul]
  exact aux _ _ _ (Real.exp_pos _)

def grad (f : Fin 128 → ℝ) (s : ℝ) : Ideal := ⟨f,s⁻¹,s⁻¹,1,s⟩
theorem gradEq (o : Port) (pc : ℕ) (f : Fin 128 → ℝ) (s : ℝ) (nz : s ≠ 0) :
    reference o pc (grad f s) = ∑ j, f j := by
  rw [restore _ _ _ (by simp [shift,grad])]
  simp [grad,nz]

def dk (a : Bwd) (r : Fin 128) (h : Fin 2) (d : Fin 64) :=
  grad (fun j => (a.PdS 0).2.2 h j r * (a.problem 0).q h j d) a.scale_softmax

def dv (a : Bwd) (r : Fin 128) (h : Fin 2) (d : Fin 64) :=
  grad (fun j => (a.PdS 0).2.1 h j r * a.dout 0 j h d) 1

def dq (a : Bwd) (r : Fin 128) (h : Fin 2) (d : Fin 64) :=
  grad (fun j => (a.PdS 0).2.2 h r j *
    Tensor.repeat_interleave (a.problem 0).k 1 h j d) a.scale_softmax

abbrev main := flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec
  (𝕜 := ℝ) 1 2 1 64 128 1 len len

def KeyValue (c : Raw.Code) (p : Dense.Program) : Prop :=
  ∀ (a : Bwd) (r : Fin 128) (h : Fin 2) (d : Fin 64),
    a.scale_softmax ≠ 0 → Bound c p .dk r h d (dk a r h d) ((main.f_math 0 a).dk 0 r h d) ∧
    Bound c p .dv r h d (dv a r h d) ((main.f_math 0 a).dv 0 r h d)

theorem keyValue {c p rs ev} (ok : StoreJoin.Checked c p 1 rs ev) :
    KeyValue c p := by
  intro a r h d nz
  exact ⟨bind ok r h d _ _ (fun pc => gradEq .dk pc _ _ nz),
    bind ok r h d _ _ (fun pc => gradEq .dv pc _ 1 one_ne_zero)⟩

def queryResult (a : Bwd) (r : Fin 128) (h : Fin 2) (d : Fin 64) :=
  ((flash_bwd_convert_dq_kernel_spec 1 1 2 64 len).f_math ()
    ⟨main.f_machine 0 a,a.scale_softmax⟩).dq 0 r h d

def Query (c : Raw.Code) (p : Dense.Program) : Prop :=
  ∀ (a : Bwd)
    (r : Fin 128) (h : Fin 2) (d : Fin 64),
    a.scale_softmax ≠ 0 → a.softcap = 0 → Bound c p .dq r h d (dq a r h d) (queryResult a r h d)

theorem query {c p rs ev} (ok : StoreJoin.Checked c p 2 rs ev) :
    Query c p := by
  intro a r h d nz cap
  apply bind ok r h d
  intro pc
  unfold dq
  rw [gradEq _ _ _ _ nz]
  let f := (a.PdS 0).2.2 h r
  let k := fun j => Tensor.repeat_interleave (a.problem 0).k 1 h j d
  let sel := fun (s : Fin 1) (j : Fin 128) => decide (Tensor.getOr a.keySplit j.val s = s)
  change (∑ j, f j * k j) =
    a.scale_softmax * ∑ s : Fin 1, (0 + (∑ j, (if !(sel s j) then 0 else f j)*k j) /
      (if a.softcap = 0 then a.scale_softmax else a.softcap))
  have all (s : Fin 1) (j : Fin 128) : sel s j = true := decide_eq_true (Subsingleton.elim _ _)
  simp only [all,cap,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,zero_add,
    Fin.sum_univ_one,mul_div_cancel₀ _ nz]

end Hcu.Attention.Fold
end
#print axioms Hcu.Attention.Fold.forward
#print axioms Hcu.Attention.Fold.keyValue
#print axioms Hcu.Attention.Fold.query
