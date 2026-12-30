import Std

/-!
Specification lemmas for a 64 x 256 x 128 masked prefetch launch.
The scheduling, indexing and arithmetic premises must be discharged
separately for each binary. This file does not assert an ISA refinement.
-/
namespace Hcu.Masked

inductive Row where
  | dot | zero | untouched
  deriving DecidableEq, Repr

def classify (rows valid i : Nat) : Row :=
  if i ≥ rows ∨ i/64 ≥ (valid+63)/64 then .untouched
  else if i < valid then .dot else .zero

theorem partition (rows valid i : Nat) (hv : valid ≤ rows) :
    (classify rows valid i = .dot ↔ i < valid) ∧
    (classify rows valid i = .zero ↔ valid ≤ i ∧ i < rows ∧ i < 64*((valid+63)/64)) ∧
    (classify rows valid i = .untouched ↔ rows ≤ i ∨ 64*((valid+63)/64) ≤ i) := by
  unfold classify
  split <;> try split
  all_goals simp <;> omega

-- A concrete counterexample to "masked rows are always preserved".
theorem tail_example : (∀ i : Fin 63, classify 65 1 (i.val+1) = .zero) ∧
    classify 65 1 64 = .untouched := by decide +kernel

def shuffle (j : Nat) := (j%2)*16 + (j%8)/2*4 + j/8
def unshuffle (q : Nat) := (q%4)*8 + (q/4%4)*2 + q/16

theorem order : (∀ j : Fin 32, shuffle j.val < 32 ∧ unshuffle (shuffle j.val) = j.val) ∧
    (∀ q : Fin 32, unshuffle q.val < 32 ∧ shuffle (unshuffle q.val) = q.val) := by
  decide +kernel

-- One expert, columns in multiples of 32. Return BF16 element offsets.
def pack (n j k : Nat) :=
  let q := 32*(j/32) + shuffle (j%32)
  (((k/32*(n/16) + q/16)*4 + (k%32)/8)*16 + q%16)*8 + k%8

def unpack (n p : Nat) :=
  let q := (p/512 % (n/16))*16 + p/8%16
  (32*(q/32) + unshuffle (q%32), p/512/(n/16)*32 + p/128%4*8 + p%8)

-- The local lane permutation inside a single 32x32 slab.
set_option maxHeartbeats 4000000 in
theorem slab : ∀ j k : Fin 32, pack 32 j.val k.val < 1024 ∧
    unpack 32 (pack 32 j.val k.val) = (j.val,k.val) := by decide +kernel

-- A persistent launch assigns every linear tile to precisely one block
-- and one trip. The prefix count for empty experts contributes zero.
theorem unique_owner (tile grid : Nat) (hg : 0 < grid) :
    ∃ b trip, b < grid ∧ b + grid*trip = tile ∧
    ∀ i t, i < grid → i + grid*t = tile → i = b ∧ t = trip := by
  refine ⟨tile%grid,tile/grid,Nat.mod_lt _ hg,Nat.mod_add_div _ _,?_⟩
  intro i t hi eq
  subst tile
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hg,
      Nat.div_eq_of_lt hi, Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem k_stage (k : Nat) :
    (k%2 ≠ (k+1)%2) ∧ ((k+2)%2 = k%2) ∧
    (∀ i, i < 8192 → 2*(8192*(k%2)+i)+2 ≤ 32768) := by
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  omega

-- All values below are signed integers in a common fixed-point scale.
-- Record the exact reference term separately from the measured accumulator.
-- This additive residual model also works for cancellation. It assumes
-- neither left-to-right FP32 evaluation nor relative accuracy near zero.
structure Step where
  exactTerm : Int
  observed : Int
  budget : Int

def Local : Int → List Step → Prop
  | _, [] => True
  | prev, h::t =>
    let residual := h.observed - (prev+h.exactTerm);
    -h.budget ≤ residual ∧ residual ≤ h.budget ∧ Local h.observed t

def last : Int → List Step → Int
  | a, [] => a
  | _, s::ss => last s.observed ss

def total (ss : List Step) := (ss.map Step.exactTerm).sum
def bound (ss : List Step) := (ss.map Step.budget).sum

theorem aggregate (prev : Int) (ss : List Step) (ok : Local prev ss) :
    let err := last prev ss - (prev + total ss);
    -bound ss ≤ err ∧ err ≤ bound ss := by
  induction ss generalizing prev with
  | nil => simp [last,total,bound]
  | cons h t ih =>
    obtain ⟨lo,hi,rest⟩ := ok
    have htail := ih h.observed rest
    simp only [last,total,bound,List.map_cons,List.sum_cons] at htail ⊢
    omega

theorem rounded (prev final conversion : Int) (ss : List Step) (ok : Local prev ss)
    (lo : -conversion ≤ final - last prev ss) (hi : final - last prev ss ≤ conversion) :
    -(bound ss + conversion) ≤ final - (prev + total ss) ∧
    final - (prev + total ss) ≤ bound ss + conversion := by
  have := aggregate prev ss ok
  omega

end Hcu.Masked
