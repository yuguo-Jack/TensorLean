import Std

/-!
Event-level contract for the pingpong probe. Generation g writes slot g%2
and is read during phase g+1 (the final phase drains). Times refer to one
LDS word. The ordering and read-from premises need separate ISA justification.
-/
namespace Hcu.PingPong

def address (g lane : Nat) := 256*(g%2) + 4*lane

theorem same_word {g h a b : Nat} (ha : a < 64) (hb : b < 64) :
    address g a = address h b ↔ g%2 = h%2 ∧ a = b := by
  unfold address
  omega

theorem coverage (g lane : Nat) (hi : lane < 64) :
    address g lane + 4 ≤ 512 ∧ address g lane % 4 = 0 ∧
    (∃ reader, reader < 64 ∧ (reader + 1) % 64 = lane ∧
      ∀ other, other < 64 → (other + 1) % 64 = lane → other = reader) := by
  unfold address
  refine ⟨by omega, by omega, (lane + 63) % 64, by omega, by omega, ?_⟩
  intro other _ _
  omega

structure Schedule (n : Nat) where
  write : Nat → Nat
  gate : Nat → Nat
  read : Nat → Nat
  done : Nat → Nat
  issued : ∀ g, g < n → write g < gate g
  released : ∀ g, g < n → gate g < read g
  duration : ∀ g, g < n → read g ≤ done g
  advance : ∀ g, g+1 < n → gate g < write (g+1)
  -- The final drain needs no additional barrier.
  consumed : ∀ g, g+1 < n → done g < gate (g+1)

variable {n : Nat} (s : Schedule n)

theorem writesOrdered {a b : Nat} (lt : a < b) (valid : b < n) : s.write a < s.write b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h := Nat.lt_trans (s.issued b (by omega)) (s.advance b valid)
    by_cases eq : a = b
    · subst a
      exact h
    · exact Nat.lt_trans (ih (by omega) (by omega)) h

theorem publish (g : Nat) (hg : g < n) : s.write g < s.read g :=
  Nat.lt_trans (s.issued g hg) (s.released g hg)

theorem reuse {g h : Nat} (lt : g < h) (valid : h < n) (same : g%2 = h%2) :
    s.done g < s.write h := by
  have next := Nat.lt_trans (s.consumed g (by omega)) (s.advance (g+1) (by omega))
  by_cases eq : g+2 = h
  · subst h
    exact next
  · exact Nat.lt_trans next (writesOrdered s (by omega) valid)

/-- A memory rule, kept explicit. The selected writer is to the same slot,
    precedes this read, and no later write to that slot precedes the read. -/
def Latest (g writer : Nat) : Prop :=
  writer < n ∧ writer%2 = g%2 ∧ s.write writer < s.read g ∧
  ∀ j, j < n → j%2 = g%2 → s.write j < s.read g → s.write j ≤ s.write writer

theorem source {g w : Nat} (hg : g < n) (choice : Latest s g w) : w = g := by
  obtain ⟨hw, slot, prior, last⟩ := choice
  by_cases smaller : w < g
  · have := last g hg rfl (publish s g hg)
    have := writesOrdered s smaller hg
    omega
  by_cases larger : g < w
  · have := reuse s larger hw slot.symm
    have := s.duration g hg
    omega
  omega

theorem current {g : Nat} (hg : g < n) : Latest s g g := by
  refine ⟨hg, rfl, publish s g hg, ?_⟩
  intro j hj slot prior
  by_cases earlier : j < g
  · exact Nat.le_of_lt (writesOrdered s earlier hg)
  by_cases later : g < j
  · have := reuse s later hj slot.symm
    have := s.duration g hg
    omega
  rw [show j = g by omega]
  exact Nat.le_refl _

/-- The schedule constraints are satisfiable for every trip count. -/
def exampleSchedule (count : Nat) : Schedule count where
  write g := 3*g
  gate g := 3*g + 1
  read g := 3*g + 2
  done g := 3*g + 2
  issued := by intros; omega
  released := by intros; omega
  duration := by intros; omega
  advance := by intros; omega
  consumed := by intros; omega

/-- Two slots plus correct timing alone do not constrain an arbitrary
    old read. For the third generation the first still aliases. -/
example (s : Schedule 3) : 0%2 = 2%2 ∧ s.write 0 < s.read 2 ∧ ¬ Latest s 2 0 := by
  refine ⟨rfl, Nat.lt_trans (writesOrdered s (by decide) (by decide)) (publish s 2 (by decide)), ?_⟩
  intro h
  have := source s (by decide) h
  omega

end Hcu.PingPong
