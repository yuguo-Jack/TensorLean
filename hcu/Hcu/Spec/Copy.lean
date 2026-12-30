import Hcu.Sem.Wave

namespace Hcu.Copy
open Gfx938

abbrev Memory := Nat → BitVec 32

/-- The client supplies two disjoint, aligned capacity-word regions at byte addresses.
    The surrounding memory is unconstrained. -/
structure Layout (cap x y : Nat) : Prop where
  alignedX : x % 4 = 0
  alignedY : y % 4 = 0
  fitsX : x + 4*cap ≤ 2^64
  fitsY : y + 4*cap ≤ 2^64
  separate : x + 4*cap ≤ y ∨ y + 4*cap ≤ x

def expected (n i : Nat) : Trace :=
  if i < n then ⟨some (4*i), some (4*i)⟩ else {}

/-- Source and destination are byte addresses of a word, with 64-bit addition. -/
def Transfer (p : List Nat) (cap x y lane r w : Nat) : Prop :=
  lane < cap ∧ ∃ a b, execute p lane = some ⟨some a, some b⟩ ∧
    r = (x+a) % 2^64 ∧ w = (y+b) % 2^64

/-- A completed store commits the value of its one input read. No external writers.
    Untouched word locations retain their initial contents. -/
def Commits (p : List Nat) (cap x y : Nat) (m out : Memory) : Prop :=
  (∀ i r w, Transfer p cap x y i r w → out w = m r) ∧
  (∀ w, (¬ ∃ i r, Transfer p cap x y i r w) → out w = m w)

def Post (cap n x y : Nat) (m out : Memory) : Prop :=
  (∀ i, i < n → out (y+4*i) = m (x+4*i)) ∧
  (∀ i, n ≤ i → i < cap → out (y+4*i) = m (y+4*i)) ∧
  (∀ i, i < cap → out (x+4*i) = m (x+4*i)) ∧
  (∀ w, (∀ i, i < n → w ≠ y+4*i) → out w = m w)

/-- Normal completion in the projected instruction model, exact footprint,
    no conflicting writers, and a non-vacuous final-state statement. -/
structure Root (p : List Nat) (cap n : Nat) : Prop where
  launch : cap = 64 ∨ cap = 128
  length : n ≤ cap
  lanes : ∀ i, i < cap → execute p i = some (expected n i)
  footprint : ∀ x y, Layout cap x y → ∀ i r w,
    Transfer p cap x y i r w ↔ i < n ∧ r = x+4*i ∧ w = y+4*i
  safety : ∀ x y, Layout cap x y → ∀ i r w, Transfer p cap x y i r w →
    r % 4 = 0 ∧ w % 4 = 0 ∧ x ≤ r ∧ r+4 ≤ x+4*cap ∧ y ≤ w ∧ w+4 ≤ y+4*cap
  disjoint : ∀ x y, Layout cap x y → ∀ i j r s u v,
    Transfer p cap x y i r u → Transfer p cap x y j s v →
    (u+4 ≤ s ∨ s+4 ≤ u) ∧ (i ≠ j → u+4 ≤ v ∨ v+4 ≤ u)
  commits : ∀ x y, Layout cap x y → ∀ m, ∃ out, Commits p cap x y m out
  functional : ∀ x y, Layout cap x y → ∀ m out, Commits p cap x y m out → Post cap n x y m out

end Hcu.Copy
