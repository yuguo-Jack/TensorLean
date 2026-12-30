import Hcu.Check.Copy

/-!
A schedule orders the completed stores, each using its matching read.
Read completion can be earlier: the source of every transfer is invariant
at every prefix, including prefixes before the matching store. This model
does not assume a specific order across waves or lanes.
-/
namespace Hcu.Copy

structure Move where
  item : Nat
  src : Nat
  dst : Nat
  deriving DecidableEq

def moves (n x y : Nat) : List Move :=
  (List.range n).map fun i => ⟨i, x+4*i, y+4*i⟩

def put (m : Memory) (e : Move) : Memory :=
  fun a => if a = e.dst then m e.src else m a

def finish : List Move → Memory → Memory
  | [], m => m
  | e :: tail, m => finish tail (put m e)

variable {p : List Nat} {cap n x y : Nat}

private theorem preserves (sched : List Move) (m : Memory) (a : Nat)
    (h : ∀ e ∈ sched, a ≠ e.dst) : finish sched m a = m a := by
  induction sched generalizing m with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.forall_mem_cons] at h
    rw [finish, ih _ h.2]
    simp [put, h.1]

private theorem delivered (root : Root p cap n) (layout : Layout cap x y)
    (sched : List Move) (m : Memory)
    (valid : ∀ e ∈ sched, Transfer p cap x y e.item e.src e.dst)
    (e : Move) (mem : e ∈ sched) : finish sched m e.dst = m e.src := by
  have tr := valid e mem
  induction sched generalizing m with
  | nil => contradiction
  | cons a tail ih =>
    simp only [List.forall_mem_cons] at valid
    rw [finish]
    by_cases later : e ∈ tail
    · rw [ih _ valid.2 later]
      have h := (root.disjoint x y layout _ _ _ _ _ _ valid.1 tr).1
      simp [put, show e.src ≠ a.dst by omega]
    · have eq := (List.mem_cons.mp mem).resolve_right later
      subst a
      rw [preserves]
      · simp [put]
      · intro b hb
        have tb := valid.2 b hb
        have h := (root.disjoint x y layout _ _ _ _ _ _ tr tb).2
        have ne : e.item ≠ b.item := by
          intro equal
          obtain ⟨_, he, ke⟩ := (root.footprint x y layout _ _ _).mp tr
          obtain ⟨_, hb', kb⟩ := (root.footprint x y layout _ _ _).mp tb
          have same : e = b := by
            cases e
            cases b
            simp_all only
          exact later (same.symm ▸ hb)
        have := h ne
        omega

theorem membership (root : Root p cap n) (layout : Layout cap x y)
    (e : Move) : e ∈ moves n x y ↔ Transfer p cap x y e.item e.src e.dst := by
  rw [root.footprint x y layout]
  cases e with
  | mk i r w =>
    simp only [moves, List.mem_map, List.mem_range, Move.mk.injEq]
    constructor
    · rintro ⟨_, hi, rfl, rfl, rfl⟩
      exact ⟨hi, rfl, rfl⟩
    · rintro ⟨hi, rfl, rfl⟩
      exact ⟨_, hi, rfl, rfl, rfl⟩

theorem schedule_commits (root : Root p cap n) (layout : Layout cap x y)
    (m : Memory) (sched : List Move) (order : sched.Perm (moves n x y)) :
    Commits p cap x y m (finish sched m) := by
  have valid : ∀ e, e ∈ sched ↔ Transfer p cap x y e.item e.src e.dst :=
    fun e => order.mem_iff.trans (membership root layout e)
  constructor
  · intro i r w tr
    exact delivered root layout sched m (fun e => (valid e).mp)
      ⟨i, r, w⟩ ((valid _).mpr tr)
  · intro w h
    apply preserves
    intro e he eq
    subst w
    exact h ⟨_, _, (valid e).mp he⟩

/-- A result exported by the CLI contains both the exact machine trace and
    correctness under arbitrary permutations of all its completed stores. -/
structure Verified (p : List Nat) (cap n : Nat) : Prop extends Root p cap n where
  anyOrder : ∀ x y, Layout cap x y → ∀ m sched, List.Perm sched (moves n x y) →
    Post cap n x y m (finish sched m)
  stableReads : ∀ x y, Layout cap x y → ∀ m pre rest,
    List.Perm (pre ++ rest) (moves n x y) → ∀ i r w, Transfer p cap x y i r w →
    finish pre m r = m r

theorem reconstruct (root : Root p cap n) : Verified p cap n := by
  refine ⟨root, ?_, ?_⟩
  · intro x y l m sched order
    exact root.functional x y l m _ (schedule_commits root l m sched order)
  · intro x y l m pre rest order i r w tr
    apply preserves
    intro e he
    have hm := (membership root l e).mp (order.mem_iff.mp (List.mem_append_left rest he))
    have h := (root.disjoint x y l _ _ _ _ _ _ hm tr).1
    omega

end Hcu.Copy
