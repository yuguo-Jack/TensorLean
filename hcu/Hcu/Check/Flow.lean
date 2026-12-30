import Hcu.Check.Attention

namespace Hcu.Attention

/-- A backward slice of one half of a packed input to the next MMAC.
Each member is an instruction index or a VGPR index. -/
structure Flow where
  pack : Nat
  dst : Nat
  half : Nat
  src : Nat
  affine : Nat
  score : Nat
  gain : Nat
  bias : Nat
  z : Nat
  exponential : Nat
  arg : Nat
  p : Nat
  sub : Nat
  dp : Nat
  delta : Nat
  diff : Nat
  mul : Nat
  left : Nat
  right : Nat
  gradient : Nat
  dpPC : Nat
  deltaPC : Nat
  deriving Inhabited

def Flow.ok (s : Flow) : Bool :=
  s.half < 2 && s.affine < s.exponential && s.exponential < s.pack && s.arg == s.z &&
  if s.mul == 0 then s.src == s.p && s.sub == 0
  else s.exponential < s.sub && s.dpPC < s.sub && s.deltaPC < s.sub &&
    s.sub < s.mul && s.mul < s.pack && s.diff != s.p &&
    s.left == s.diff && s.right == s.p && s.src == s.gradient

/-- No exactness axiom on individual operations. In particular the
    conversion may round and EXP may be an approximation. -/
structure Ops (α : Type) where
  fma : α → α → α → α
  exp2 : α → α
  sub : α → α → α
  mul : α → α → α
  convert : α → α

variable {α : Type}

def update (rf : Nat → α) (d : Nat) (v : α) : Nat → α :=
  fun r => if r = d then v else rf r

-- Score, scale, bias, dP and delta are live-ins to this slice. Reads
-- from outside it use the per-PC entry state, not the initial register file.
def replay (op : Ops α) (rf : Nat → Nat → α) (s : Flow) : α :=
  let r := rf s.affine
  let z := update r s.z (op.fma (r s.score) (r s.gain) (r s.bias))
  let p := update z s.p (op.exp2 (z s.arg))
  let out := if s.mul = 0 then p else
    let u := rf s.sub
    let d := update p s.diff (op.sub (u s.dp) (u s.delta))
    update d s.gradient (op.mul (d s.left) (d s.right))
  op.convert (out s.src)

def formula (op : Ops α) (rf : Nat → Nat → α) (s : Flow) : α :=
  let r := rf s.affine
  let p := op.exp2 (op.fma (r s.score) (r s.gain) (r s.bias))
  let u := rf s.sub
  op.convert (if s.mul = 0 then p else op.mul (op.sub (u s.dp) (u s.delta)) p)

theorem realization {s : Flow} (ok : s.ok = true) (op : Ops α) (rf : Nat → Nat → α) :
    replay op rf s = formula op rf s := by
  by_cases h : s.mul = 0
  · simp only [Flow.ok,h,beq_self_eq_true,ite_true,Bool.and_eq_true,beq_iff_eq] at ok
    simp [replay,formula,h,update,ok.1.2,ok.2.1]
  · have ne : (s.mul == 0) = false := by simp [h]
    simp only [Flow.ok,ne,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
    obtain ⟨⟨_,arg⟩,⟨⟨⟨⟨_,diff⟩,left⟩,right⟩,out⟩⟩ := ok
    simp [replay,formula,h,update,arg,left,right,out,Ne.symm diff]

def covers (fs : List Flow) (pc reg : Nat) : Bool :=
  [0,1].all fun half => fs.any fun s =>
    s.pack == pc && s.dst == reg && s.half == half

def supplied (fs : List Flow) (qs : List Chain) : Bool :=
  fs.all Flow.ok && qs.all fun q => !q.transposed || q.steps.all fun s =>
    covers fs s.lo s.a && covers fs s.hi (s.a+1)

def Connected (fs : List Flow) (qs : List Chain) : Prop :=
  ∀ q ∈ qs, q.transposed = true → ∀ s ∈ q.steps,
    ∀ pair ∈ [(s.lo,s.a),(s.hi,s.a+1)], ∀ h ∈ [0,1],
      ∃ f ∈ fs, f.pack = pair.1 ∧ f.dst = pair.2 ∧ f.half = h ∧
        ∀ (α : Type) (op : Ops α) (rf : Nat → Nat → α), replay op rf f = formula op rf f

theorem connect {fs qs} (ok : supplied fs qs = true) : Connected fs qs := by
  simp only [supplied,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true'] at ok
  intro q hq mode s hs pair hp i hi
  have a := (ok.2 q hq).resolve_left (by simp [mode]) s hs
  have h : covers fs pair.1 pair.2 = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact a.1
    · exact a.2
  simp only [covers,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨f,mem,⟨pc,r⟩,part⟩ := h i hi
  exact ⟨f,mem,pc,r,part,fun _ op rf => realization (ok.1 f mem) op rf⟩

end Hcu.Attention
