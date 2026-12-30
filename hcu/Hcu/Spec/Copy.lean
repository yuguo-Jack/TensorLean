import Hcu.Sem.Wave

namespace Hcu.Copy
open Gfx938

abbrev Memory := Nat → BitVec 32

/-- The client supplies two disjoint, aligned 64-word regions at byte addresses.
    The surrounding memory is unconstrained. -/
structure Layout (x y : Nat) : Prop where
  alignedX : x % 4 = 0
  alignedY : y % 4 = 0
  fitsX : x + 256 ≤ 2^64
  fitsY : y + 256 ≤ 2^64
  separate : x + 256 ≤ y ∨ y + 256 ≤ x

def expected (n i : Nat) : Trace :=
  if i < n then ⟨some (4*i), some (4*i)⟩ else {}

/-- Source and destination are byte addresses of a word, with 64-bit addition. -/
def Transfer (p : List Nat) (x y lane r w : Nat) : Prop :=
  lane < 64 ∧ ∃ a b, execute p lane = some ⟨some a, some b⟩ ∧
    r = (x+a) % 2^64 ∧ w = (y+b) % 2^64

/-- A completed store commits the value of its one input read. No external writers.
    Untouched word locations retain their initial contents. -/
def Commits (p : List Nat) (x y : Nat) (m out : Memory) : Prop :=
  (∀ i r w, Transfer p x y i r w → out w = m r) ∧
  (∀ w, (¬ ∃ i r, Transfer p x y i r w) → out w = m w)

def Post (n x y : Nat) (m out : Memory) : Prop :=
  (∀ i, i < n → out (y+4*i) = m (x+4*i)) ∧
  (∀ i, n ≤ i → i < 64 → out (y+4*i) = m (y+4*i)) ∧
  (∀ i, i < 64 → out (x+4*i) = m (x+4*i)) ∧
  (∀ w, (∀ i, i < n → w ≠ y+4*i) → out w = m w)

/-- Normal completion in the projected instruction model, exact footprint,
    no conflicting writers, and a non-vacuous final-state statement. -/
structure Root (p : List Nat) (n : Nat) : Prop where
  length : n ≤ 64
  lanes : ∀ i, i < 64 → execute p i = some (expected n i)
  footprint : ∀ x y, Layout x y → ∀ i r w,
    Transfer p x y i r w ↔ i < n ∧ r = x+4*i ∧ w = y+4*i
  safety : ∀ x y, Layout x y → ∀ i r w, Transfer p x y i r w →
    r % 4 = 0 ∧ w % 4 = 0 ∧ x ≤ r ∧ r+4 ≤ x+256 ∧ y ≤ w ∧ w+4 ≤ y+256
  disjoint : ∀ x y, Layout x y → ∀ i j r s u v,
    Transfer p x y i r u → Transfer p x y j s v →
    (u+4 ≤ s ∨ s+4 ≤ u) ∧ (i ≠ j → u+4 ≤ v ∨ v+4 ≤ u)
  commits : ∀ x y, Layout x y → ∀ m, ∃ out, Commits p x y m out
  functional : ∀ x y, Layout x y → ∀ m out, Commits p x y m out → Post n x y m out

end Hcu.Copy
