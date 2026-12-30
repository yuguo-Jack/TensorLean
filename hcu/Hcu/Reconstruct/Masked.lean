import Hcu.Sem.Masked
import Hcu.Check.Reduction
import Hcu.Sem.MmacLayout

/-! Logical reconstruction for one 64×256 tile. A fragment consists of four
consecutive BF16 elements per lane. A pair of MMACs consumes the lower and
upper halves of eight elements. Their logical K order is a permutation. -/
namespace Hcu.Masked
open Hcu.Reduction Hcu.Mmac16

def logicalK (t : Nat) := 32*(t/32) + 8*(t%16/4) + 4*(t%32/16) + t%4

set_option maxHeartbeats 4000000 in
theorem orderK : ((List.range 128).map logicalK).Perm (List.range 128) := by
  have unique : ((List.range 128).map logicalK).Nodup := by decide +kernel
  apply (List.perm_ext_iff_of_nodup unique List.nodup_range).mpr
  intro a
  rw [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have := List.mem_range.mp hx
    unfold logicalK
    omega
  · intro small
    have all : ∀ k : Fin 128, k.val ∈ (List.range 128).map logicalK := by decide +kernel
    exact List.mem_map.mp (all ⟨a,small⟩)

private theorem sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

-- A dot may use an arbitrary initial accumulator. Reordering here is
-- valid for the exact reference sum only.
theorem reassemble (term : Nat → Int) (acc : Int) :
    acc + ((List.range 128).map fun t => term (logicalK t)).sum =
      acc + ((List.range 128).map term).sum := by
  have h := sum_perm (orderK.map term)
  rw [List.map_map] at h
  exact congrArg (acc + ·) h

-- j: MMAC ordinal, s: per-wave physical output slot, u: inner element.
def contribution (j u : Nat) := 32*(j/32) + 8*(u/4) + 4*(j%2) + u%4
def row (j s : Nat) := 16*(j%32/8) + rc s
def column (wave j s : Nat) :=
  32*(4*(j%8/4)+wave) + 8*(s/64) + 2*(s%4) + j%4/2

theorem from_b (wave j s : Nat) (hw : wave < 4) (hs : s < 256) :
    let q := 16*(j%4/2) + col s
    column wave j s < 256 ∧ column wave j s / 32 = 4*(j%8/4) + wave ∧
      shuffle (column wave j s % 32) = q := by
  have hq : col s < 16 := (all_slots hs).2.2.1
  have small : 16*(j%4/2) + col s < 32 := by omega
  have inv := (order.2 ⟨_,small⟩).2
  dsimp only at inv
  let q := 16*(j%4/2)+col s
  have low : unshuffle q = 8*(s/64)+2*(s%4)+j%4/2 := by
    have all : ∀ a : Fin 2, ∀ b : Fin 256,
        unshuffle (16*a.val + col b.val) = 8*(b.val/64)+2*(b.val%4)+a.val := by decide +kernel
    exact all ⟨j%4/2,by omega⟩ ⟨s,hs⟩
  have h := (order.2 ⟨_,small⟩).1
  dsimp only at h
  have eq : column wave j s % 32 = unshuffle q := by unfold column; omega
  rw [eq]
  exact ⟨by unfold column; omega,by unfold column; omega,inv⟩

theorem fragments {wave j s u : Nat} (hw : wave < 4) (hj : j < 128)
    (hs : s < 256) (hu : u < 16) :
    row j s < 64 ∧ column wave j s < 256 ∧ contribution j u < 128 ∧
    contribution j u = logicalK (32*(j/32)+16*(j%2)+u) ∧
    request j = 4*(j/32)+2*(j%8/4)+j%4/2 ∧
    accum j = 61 - 16*(j%32/8) - 8*(j%8/4) - 4*(j%4/2) ∧
    (inputSlot (rc s) u)/4 = rc s + 16*(u/4) ∧
    (inputSlot (col s) u)/4 = col s + 16*(u/4) := by
  refine ⟨?_,(from_b wave j s hw hs).1,?_,?_,?_,?_,?_,?_⟩
  · unfold row rc; omega
  · unfold contribution; omega
  · unfold contribution logicalK; omega
  · unfold request; omega
  · unfold accum; omega
  · unfold inputSlot; omega
  · unfold inputSlot; omega

-- The 4 waves × 4 row strips × 2 column pairs × 64 lanes × 8 BF16
-- values per store cover each point once, before the boundary predicate.
def dst (w m p l e : Nat) :=
  (16*m+l%16, 128*p+32*w+8*(l/16)+e)

theorem owner {r c : Nat} (hr : r < 64) (hc : c < 256) :
    ∃ w m p l e, w < 4 ∧ m < 4 ∧ p < 2 ∧ l < 64 ∧ e < 8 ∧ dst w m p l e = (r,c) ∧
      ∀ a b d f g, a < 4 → b < 4 → d < 2 → f < 64 → g < 8 →
        dst a b d f g = (r,c) → (a,b,d,f,g) = (w,m,p,l,e) := by
  refine ⟨c%128/32,r/16,c/128,r%16+16*(c%32/8),c%8,by omega,by omega,by omega,
    by omega,by omega,?_,?_⟩
  · simp only [dst,Prod.mk.injEq]; omega
  · intro a b d f g ha hb hd hf hg he
    simp only [dst,Prod.mk.injEq] at he ⊢
    omega

end Hcu.Masked

namespace Hcu.Masked
open Hcu.Reduction

-- Link the decoded ordinal and address-layout lemmas. This stops at
-- register provenance: the values of the base pointers, LDS publication
-- and B-address ALU still require a full-kernel refinement.
def Slice (words : List Nat) (ins : List (List Nat)) : Prop :=
  Checked words ins ∧
  (∀ wave j s u, wave < 4 → j < 128 → s < 256 → u < 16 →
    row j s < 64 ∧ column wave j s < 256 ∧ contribution j u < 128 ∧
    contribution j u = logicalK (32*(j/32)+16*(j%2)+u) ∧
    request j = 4*(j/32)+2*(j%8/4)+j%4/2 ∧
    accum j = 61 - 16*(j%32/8) - 8*(j%8/4) - 4*(j%4/2)) ∧
  ∀ (term : Nat → Int) (acc : Int),
    acc + ((List.range 128).map fun t => term (logicalK t)).sum =
      acc + ((List.range 128).map term).sum

theorem certify {words : List Nat} {ins : List (List Nat)}
    (bytes : ins.flatten = words) (ok : run ins = some terminal) : Slice words ins := by
  refine ⟨checked bytes ok,?_,reassemble⟩
  intro wave j s u hw hj hs hu
  obtain ⟨a,b,c,d,e,f,_⟩ := fragments hw hj hs hu
  exact ⟨a,b,c,d,e,f⟩

end Hcu.Masked
