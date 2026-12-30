import Std

/-!
Layout of one complete wave executing v_mmac_f32_16x16x16_bf16.
A raw slot is 4*lane + component, with least significant halfword first
for inputs and increasing register numbers for outputs.

This is an integer reference operation, not a floating point accuracy claim.
-/
namespace Hcu.Mmac16

def inputSlot (rc k : Nat) := 4 * (rc + 16 * (k / 4)) + k % 4
def outputSlot (row col : Nat) := 4 * (row + 16 * (col % 4)) + col / 4

def rc (s : Nat) := s / 4 % 16
def inner (s : Nat) := 4 * (s / 64) + s % 4
def col (s : Nat) := s / 64 + 4 * (s % 4)

theorem input_inverse {r k : Nat} (hr : r < 16) (hk : k < 16) :
    inputSlot r k < 256 ∧ rc (inputSlot r k) = r ∧ inner (inputSlot r k) = k := by
  unfold rc inner inputSlot
  omega

theorem output_inverse {r c : Nat} (hr : r < 16) (hc : c < 16) :
    outputSlot r c < 256 ∧ rc (outputSlot r c) = r ∧ col (outputSlot r c) = c := by
  have all : ∀ i j : Fin 16, outputSlot i.val j.val < 256 ∧
      rc (outputSlot i.val j.val) = i.val ∧ col (outputSlot i.val j.val) = j.val := by
    decide +kernel
  exact all ⟨r, hr⟩ ⟨c, hc⟩

theorem all_slots {s : Nat} (h : s < 256) :
    rc s < 16 ∧ inner s < 16 ∧ col s < 16 ∧ inputSlot (rc s) (inner s) = s ∧
      outputSlot (rc s) (col s) = s := by
  have all : ∀ i : Fin 256, rc i.val < 16 ∧ inner i.val < 16 ∧ col i.val < 16 ∧
      inputSlot (rc i.val) (inner i.val) = i.val ∧ outputSlot (rc i.val) (col i.val) = i.val := by
    decide +kernel
  exact all ⟨s, h⟩

/-- Predicted physical output of the basis experiment. -/
def pairing (a b : Nat) : Option Nat :=
  if inner a = inner b then some (outputSlot (rc a) (rc b)) else none

theorem pair_iff {r c k l : Nat} (hr : r < 16) (hc : c < 16) (hk : k < 16) (hl : l < 16) :
    pairing (inputSlot r k) (inputSlot c l) =
      if k = l then some (outputSlot r c) else none := by
  have ha := input_inverse hr hk
  have hb := input_inverse hc hl
  rw [pairing, ha.2.1, ha.2.2, hb.2.1, hb.2.2]

abbrev Tile := Nat → Nat → Int
abbrev Fragment := Nat → Int

def math (a b c : Tile) (r j : Nat) : Int :=
  c r j + ((List.range 16).map (fun k => a r k * b k j)).sum

def packed (a b c : Fragment) (s : Nat) : Int :=
  c s + ((List.range 16).map (fun k =>
    a (inputSlot (rc s) k) * b (inputSlot (col s) k))).sum

theorem reconstruct (a b c : Tile) (s : Nat) (h : s < 256) :
    packed (fun i => a (rc i) (inner i)) (fun i => b (inner i) (rc i))
      (fun i => c (rc i) (col i)) s = math a b c (rc s) (col s) := by
  unfold math packed
  congr 2
  apply List.map_congr_left
  intro k hk
  have hr := (all_slots h).1
  have hc := (all_slots h).2.2.1
  have ha := input_inverse hr (List.mem_range.mp hk)
  have hb := input_inverse hc (List.mem_range.mp hk)
  dsimp only
  rw [ha.2.1, ha.2.2, hb.2.1, hb.2.2]

-- A[0,5] and B[5,2] in lanes 16 and 18, producing D[0,2] in lane 32.
example : pairing 65 73 = some 128 := by decide

end Hcu.Mmac16
