import Hcu.Check.Exchange

namespace Hcu.Attention

/-- One projected MMAC with its B producer, counter witness and A producers.
PCs count instructions relative to the ELF symbol, not bytes. -/
structure Step where
  pc : Nat
  dst : Nat
  a : Nat
  b : Nat
  c : Nat
  lo : Nat
  hi : Nat
  readPC : Nat
  readReg : Nat
  waitPC : Nat
  newer : Nat
  limit : Nat
  deriving Repr, Inhabited

structure Chain where
  depth : Nat
  transposed : Bool
  seed : Nat
  steps : List Step
  deriving Inhabited

def ready (s : Step) : Bool :=
  s.lo < s.pc && s.hi < s.pc && s.readPC < s.waitPC && s.waitPC < s.pc &&
    s.limit ≤ s.newer && s.newer ≤ s.waitPC - s.readPC - 1 &&
    s.dst+4 ≤ 256 && s.a+2 ≤ 256 && s.readReg+4 ≤ 256 && s.c+4 ≤ 256

def linked (c last : Nat) : List Step → Bool
  | [] => true
  | s :: rest => s.c == c && last < s.pc && ready s && linked s.dst s.pc rest

def paired : List Step → Bool
  | [] => true
  | x :: y :: tail =>
    x.b == x.readReg && y.b == x.b+2 && x.readPC == y.readPC &&
    x.readReg == y.readReg && paired tail
  | _ => false

def valid (q : Chain) : Bool :=
  (q.depth == 4 || q.depth == 8) && q.steps.length == q.depth &&
  linked q.seed 0 q.steps &&
  if q.transposed then
    q.depth == 4 && ([0,2] : List Nat).any (fun off =>
      q.steps.all fun s => s.b == s.readReg + off)
  else paired q.steps

-- Per-instruction, pre-issue observations of half operands. These are
-- parameters: loads, softmax, conversion and loop-carried seeds are separate.
abbrev Inputs (α : Type) := Nat → Nat → Nat → Nat → α
abbrev File (α : Type) := Nat → Nat → α

variable {α : Type} [Mul α]

def products (x : Inputs α) (s : Step) (lane d : Nat) : List α :=
  (List.range 16).map fun t =>
    x s.pc (s.a + t%4/2) (lane%16 + 16*(t/4)) (t%2) *
    x s.pc (s.b + t%4/2) (4*d + lane/16 + 16*(t/4)) (t%2)

def issue [Add α] [Zero α] (x : Inputs α) (rf : File α) (s : Step) : File α :=
  fun r lane => if s.dst ≤ r ∧ r < s.dst+4 then
    rf (s.c+(r-s.dst)) lane + (products x s lane (r-s.dst)).sum
  else rf r lane

def terminal (base : Nat) : List Step → Nat
  | [] => base
  | s :: ss => terminal s.dst ss

theorem eval [Add α] [Zero α] [Std.LawfulIdentity (α := α) (· + ·) 0]
    [Std.Associative (α := α) (· + ·)] (x : Inputs α) (rf : File α) (base prev lane d : Nat) (hd : d < 4)
    (ss : List Step) (h : linked base prev ss = true) :
    (ss.foldl (issue x) rf) (terminal base ss + d) lane =
      rf (base+d) lane + (ss.flatMap (fun s => products x s lane d)).sum := by
  induction ss generalizing rf base prev with
  | nil => simp [terminal,Std.LawfulRightIdentity.right_id]
  | cons s ss ih =>
    simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.foldl_cons,terminal,ih _ _ _ h.2,List.flatMap_cons,List.sum_append]
    simp [issue, show s.dst + d < s.dst + 4 by omega,h.1.1.1,Std.Associative.assoc]

theorem arity (x : Inputs α) (lane d : Nat) (ss : List Step) :
    (ss.flatMap (fun s => products x s lane d)).length = 16*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp only [products,List.length_map,List.length_range,List.length_cons]
    omega

-- The queue consists of this read and newer events. A suffix of
-- pending requests of length ≤ limit cannot include index zero.
def Retired (s : Step) : Prop :=
  s.readPC < s.waitPC ∧ s.waitPC < s.pc ∧
    ∀ pending : Nat, pending ≤ s.limit → 0 < 1+s.newer-pending

theorem drains {base prev ss} (ok : linked base prev ss = true) :
    ∀ s ∈ ss, Retired s := by
  induction ss generalizing base prev with
  | nil => simp
  | cons s ss ih =>
    simp only [linked,Bool.and_eq_true] at ok
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · have a := ok.1.2
      simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at a
      unfold Retired
      exact ⟨by omega,by omega,by intros; omega⟩
    · exact ih ok.2 v h

def Contracts (q : Chain) : Prop :=
  (q.depth = 4 ∨ q.depth = 8) ∧ (∀ s ∈ q.steps, Retired s) ∧
  ∀ (α : Type) [Mul α] [Add α] [Zero α] [Std.LawfulIdentity (α := α) (· + ·) 0]
    [Std.Associative (α := α) (· + ·)] (x : Inputs α) (rf : File α) (lane d : Nat), lane < 64 → d < 4 →
    let ts := q.steps.flatMap (fun s => products x s lane d)
    ts.length = 16*q.depth ∧
    (q.steps.foldl (issue x) rf) (terminal q.seed q.steps+d) lane = rf (q.seed+d) lane + ts.sum

theorem certified {qs : List Chain} (ok : qs.all valid = true) :
    ∀ q ∈ qs, Contracts q := by
  intro q hq
  have check := List.all_eq_true.mp ok q hq
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at check
  exact ⟨check.1.1.1,drains check.1.2,fun _ _ _ _ _ _ x rf l d _ hd =>
    ⟨(arity ..).trans (by rw [check.1.1.2]),eval x rf q.seed 0 l d hd _ check.1.2⟩⟩

end Hcu.Attention
