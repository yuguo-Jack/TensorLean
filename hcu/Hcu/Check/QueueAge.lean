import Std

namespace Hcu.Attention.QueueAge

-- The input is a DTK projection. Ranks count younger issues of the
-- *same* class along a control-flow path. Sixteen is a sentinel for an
-- absent wait. VM global reads, DS reads and SMEM are distinct classes.
structure Row where
  refs : Nat
  dest : Nat
  kind : Nat
  vm : Nat
  lg : Nat
  next : List Nat
  pending : List (Nat × Nat)
  deriving Inhabited, Repr

abbrev Code := Array Row

-- Compact transport keeps 23k projected rows in memory only.
def unpack (i a : Nat) : Row :=
  let n := a % 4096
  let jump := a / 4096 % 4096
  let next := (if a.testBit 24 then [i+1] else []) ++ (if jump = 0 then [] else [jump-1])
  let dest := (2^((a >>> 46) % 32)-1) <<< ((a >>> 37) % 512)
  let ranks := a >>> 563
  let incoming := (List.range n).map fun k =>
    let z := ranks >>> (16*k)
    (z / 16 % 4096,z % 16)
  ⟨(a >>> 51) % 2^512, dest, (a >>> 25) % 4, (a >>> 27) % 32, (a >>> 32) % 32, next, incoming⟩

def decode (a : Array Nat) : Code :=
  ((List.range a.size).map fun i => unpack i a[i]!).toArray

def limit (r : Row) (q : Nat) := if q = 1 then r.vm else r.lg

def nextAge (r : Row) (q n : Nat) := n + if q = r.kind then 1 else 0

def covers (r : Row) (p n : Nat) :=
  r.pending.any fun e => e.1 == p && e.2 ≤ n

def valid (c : Code) (i : Nat) : Bool :=
  let r := c[i]!
  (r.next.all fun j => decide (j < c.size) && (r.dest == 0 || covers c[j]! i 0)) &&
  r.pending.all fun e =>
    let q := c[e.1]!.kind
    (r.refs &&& c[e.1]!.dest) == 0 &&
    (decide (limit r q < 16 ∧ limit r q ≤ e.2) ||
      r.next.all fun j => covers c[j]! e.1 (nextAge r q e.2))

def check (c : Code) := (List.range c.size).all (valid c)

-- The wait at rank n guarantees retirement when it allows at most n
-- remaining requests, assuming per-class issue-order retirement. An
-- absent wait must never discharge a request, even for rank >= 16.
inductive Live (c : Code) (p : Nat) : Nat → Nat → Prop
  | issue {j} (hp : p < c.size) (write : c[p]!.dest ≠ 0)
      (edge : j ∈ c[p]!.next) : Live c p j 0
  | carry {i j n} (prev : Live c p i n) (edge : j ∈ c[i]!.next)
      (still : ¬(limit c[i]! c[p]!.kind < 16 ∧ limit c[i]! c[p]!.kind ≤ n)) :
      Live c p j (nextAge c[i]! c[p]!.kind n)

def Safe (c : Code) := ∀ p i n, Live c p i n →
  i < c.size ∧ (c[i]!.refs &&& c[p]!.dest) = 0

theorem safe {c : Code} (ok : check c = true) : Safe c := by
  simp only [check,List.all_eq_true,List.mem_range,valid,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,covers,List.any_eq_true] at ok
  have inv {p i n} (live : Live c p i n) :
      i < c.size ∧ ∃ e ∈ c[i]!.pending, e.1 = p ∧ e.2 ≤ n := by
    induction live with
    | issue hp write edge =>
      have h := (ok _ hp).1 _ edge
      exact ⟨h.1,h.2.resolve_left write⟩
    | carry _ edge still ih =>
      obtain ⟨bound,e,mem,rfl,le⟩ := ih
      have h := (ok _ bound).2 e mem
      refine ⟨((ok _ bound).1 _ edge).1,?_⟩
      have wait := h.2.resolve_left (fun w => still ⟨w.1,Nat.le_trans w.2 le⟩)
      obtain ⟨a,ha,eq,small⟩ := wait _ edge
      exact ⟨a,ha,eq,Nat.le_trans small (Nat.add_le_add_right le _)⟩
  intro p i n live
  obtain ⟨bound,e,mem,rfl,_⟩ := inv live
  exact ⟨bound,((ok _ bound).2 e mem).1⟩

#print axioms safe
end Hcu.Attention.QueueAge

namespace Hcu.Attention.QueueAge

-- If a still-outstanding producer has n younger requests in its
-- ordered class, at least n+1 requests must be left in the counter.
theorem drained {n outstanding threshold : Nat}
    (older : outstanding ≥ n+1) (waited : outstanding ≤ threshold)
    (rank : threshold ≤ n) : False := by omega

-- Counterexample paths concern register readiness in this model.
-- They are not claims that the launch can take every guard, or that
-- the hardware raced on a specific run.
structure Witness where
  erase : Nat
  issue : Nat
  first : Nat
  rest : List Nat
  deriving Inhabited

def removeWait (c : Code) (i : Nat) :=
  c.set! i {c[i]! with vm := 16, lg := 16}

def follow (c : Code) (p i n : Nat) : List Nat → Bool
  | [] => (c[i]!.refs &&& c[p]!.dest) != 0
  | j::js =>
    let v := limit c[i]! c[p]!.kind
    c[i]!.next.contains j && decide (¬ (v < 16 ∧ v ≤ n)) &&
      follow c p j (nextAge c[i]! c[p]!.kind n) js

theorem conflict {c p i n js} (start : Live c p i n)
    (ok : follow c p i n js = true) : ¬ Safe c := by
  induction js generalizing i n with
  | nil =>
    simp only [follow,bne_iff_ne] at ok
    exact fun v => ok (v _ _ _ start).2
  | cons j js ih =>
    simp only [follow,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
    exact ih (.carry start ok.1.1 ok.1.2) ok.2

def violates (c : Code) (x : Witness) :=
  let d := removeWait c x.erase
  decide (x.erase < c.size ∧ x.issue < d.size) &&
  d[x.issue]!.dest != 0 && d[x.issue]!.next.contains x.first &&
  follow d x.issue x.first 0 x.rest

def Checked (c : Code) (examples : List Witness) :=
  Safe c ∧ ∀ x ∈ examples, x.erase < c.size ∧ ¬ Safe (removeWait c x.erase)

theorem certify {c xs} (ok : (check c && xs.all (violates c)) = true) : Checked c xs := by
  simp only [Bool.and_eq_true,List.all_eq_true,violates,decide_eq_true_eq,bne_iff_ne,
    List.contains_iff_mem] at ok
  refine ⟨safe ok.1,?_⟩
  intro x h
  obtain ⟨⟨⟨⟨e,i⟩,d⟩,first⟩,tail⟩ := ok.2 x h
  exact ⟨e,conflict (.issue i d first) tail⟩

#print axioms certify
end Hcu.Attention.QueueAge
