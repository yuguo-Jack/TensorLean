import Std
namespace Hcu.Attention.DotWait

-- Explicit SGPRs use 0..255 and VGPRs 256..511. A token is four
-- times that index plus 1 for VM or 2 for LGKM. The class of a wait
-- is zero if no matching queue is fully drained.
structure Row where
  refs : List Nat
  issue : List Nat
  drain : Nat
  next : List Nat
  incoming : List Nat
  deriving Inhabited, Repr

abbrev Code := Array Row

def kept (r : Row) (k : Nat) : Bool := k%4 != r.drain

def valid (c : Code) (i : Nat) : Bool :=
  let r := c[i]!
  (r.incoming.all fun k => !(r.refs.contains (k/4))) &&
  ((i+1 == c.size && r.next.isEmpty) || r.next.contains (i+1)) &&
  (r.next.all fun j => decide (i < j ∧ j < c.size) &&
    (r.issue ++ r.incoming.filter (kept r)).all fun k => c[j]!.incoming.contains k)

def check (c : Code) := !c.isEmpty && (List.range c.size).all (valid c)

-- Every path from issue through successive branches until an
-- appropriate zero-count wait. No ordering of completions is assumed.
inductive Pending (c : Code) : Nat → Nat → Prop
  | issue {i j k} (hi : i < c.size) (next : j ∈ c[i]!.next)
      (mem : k ∈ c[i]!.issue) : Pending c j k
  | keep {i j k} (pre : Pending c i k) (next : j ∈ c[i]!.next)
      (live : k%4 ≠ c[i]!.drain) : Pending c j k

def Safe (c : Code) :=
  c.size > 0 ∧ (∀ i, i < c.size →
    (i+1 = c.size ∧ c[i]!.next = []) ∨ i+1 ∈ c[i]!.next) ∧
  (∀ i j, i < c.size → j ∈ c[i]!.next → i < j ∧ j < c.size) ∧
  ∀ j k, Pending c j k → j < c.size ∧ k/4 ∉ c[j]!.refs

theorem safe {c : Code} (ok : check c = true) : Safe c := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range,
    valid,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff,List.contains_iff_mem,
    List.mem_append,List.mem_filter,decide_eq_true_eq,kept,bne_iff_ne] at ok
  have track {j k} (p : Pending c j k) : j < c.size ∧ k ∈ c[j]!.incoming := by
    induction p with
    | issue hi step mem =>
      have h := (ok.2 _ hi).2 _ step
      exact ⟨h.1.2,h.2 _ (.inl mem)⟩
    | keep _ step live ih =>
      have h := (ok.2 _ ih.1).2 _ step
      exact ⟨h.1.2,h.2 _ (.inr ⟨ih.2,live⟩)⟩
  refine ⟨?_,fun i hi => (ok.2 i hi).1.2,fun i j hi e => ((ok.2 i hi).2 j e).1,?_⟩
  · have n := ok.1
    apply Nat.pos_of_ne_zero
    intro h
    simp [Array.isEmpty,Array.eq_empty_of_size_eq_zero h] at n
  intro j k h
  have p := track h
  exact ⟨p.1,by simpa using (ok.2 j p.1).1.1 k p.2⟩

#print axioms safe
end Hcu.Attention.DotWait
