import Hcu.Gfx.Correct

/-! Reuse the full prefetch interpreter on the masked BF16 #492 and
#514 launch dimensions. In both reports the last two experts are empty.
We pass all four length words through kernarg and actually check those
groups' packets rather than truncating D after the first two experts. -/
namespace Hcu.Gfx.Spill
open Hcu.Masked.Grid

def input (two : Bool) : Input :=
  ⟨⟨200,16,32,200,if two then 200 else 0,128⟩,false,true⟩

def jobs (two : Bool) : List Tile :=
  (List.range (if two then 128 else 64)).map fun i =>
    (i/64,i%64/16,i%16,i,0)

def accepted (ws : List Nat) (two : Bool) : Bool :=
  let a := input two
  match launch ws a with
  | .error _ => false
  | .ok m =>
    conforms a (jobs two) m &&
    (List.range 4).all fun g =>
      g < (if two then 2 else 1) ||
      (List.range 200).all fun r =>
      (List.range 512).all fun q =>
        decide (cell a m g r (q*8) = some .keep)

def Protected (ws : List Nat) (two : Bool) : Prop :=
  let a := input two
  Correct ws a (jobs two) ∧
  ∃ m, launch ws a = .ok m ∧ scheduled ws a m ∧
    (Order.targets m.rounds).Pairwise (Order.Apart Order.Span.output) ∧
    (∀ g r c, (if two then 2 else 1) ≤ g → g < 4 → r < 200 → c < 4096 →
      cell a m g r c = some .keep) ∧
    cell a m 1 0 0 = some (if two then .dots 819200 4096 else .keep)

theorem protect {ws two} (h : accepted ws two = true) : Protected ws two := by
  unfold accepted at h
  dsimp only at h
  cases run : launch ws (input two) with
  | error => rw [run] at h; contradiction
  | ok mem =>
    rw [run] at h
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,
      Bool.or_eq_true,decide_eq_true_eq] at h
    have done : Correct ws (input two) (jobs two) := certify (by
      unfold check
      rw [run]
      exact h.1)
    refine ⟨done,mem,run,allSchedules run,?_,?_,?_⟩
    · obtain ⟨m,r,_,_,_,_,s,_⟩ := done
      rw [run] at r
      cases r
      exact s.2.2.2.1
    · intro g r c lo hi hr hc
      have z := (h.2 g hi).resolve_left (by omega) r hr (c/8) (by omega)
      unfold cell at *
      rwa [show c/8*8/8 = c/8 by omega] at z
    · obtain ⟨m,r,_,_,_,_,_,_,_,out⟩ := done
      rw [run] at r
      cases r
      have eq := (out 1 0 0 (by decide) (by cases two <;> decide)
        (by cases two <;> decide)).1
      rw [eq]
      cases two <;> rfl

-- Mutant with a flattened descriptor as in the two reports. Physical
-- addresses are bytes. The real gfx938 kernel uses 64-row tiles.
theorem alias_if_unclipped :
    ∀ block ∈ [64,128,256], ∃ tile lane : Nat,
      tile * block < 200 ∧ lane < block ∧
      268435456 + (tile * block + lane) * 8192 = 270073856 ∧
      268435456 + (1 * 200 + 0) * 8192 = 270073856 := by
  intro b hb
  simp at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨3,8,by decide⟩
  · exact ⟨1,72,by decide⟩
  · exact ⟨0,200,by decide⟩

end Hcu.Gfx.Spill
