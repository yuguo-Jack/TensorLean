import Hcu.Check.GridBuffer

namespace Hcu.Contiguous.BIndex
open GridBuffer Feed

-- Addresses are byte addresses relative to the start of the tagged
-- allocation. The input guard is 64 words. Source data starts at 256.
def desc (g limit : Nat) : State :=
  ⟨0x5000*2^48 + 240 + 128*g,limit,0x20000,0,0⟩

-- V_AND_OR fuses the high bits of t/2 with the low four bits of t.
-- Slot two sets bit 5 of the doubled index. Slots 1 and 3 use +80.
def packed (mask t s : Nat) :=
  let a := 2 * (((t >>> 1) &&& mask) ||| (15 &&& t))
  let b := 48 &&& t
  (if 2 ≤ s then 32 ||| a else a,b + if s%2 == 0 then 16 else 80)

def expected (g t s : Nat) :=
  64 + 2048*(t/64*32 + (if 2 ≤ s then 16 else 0) + t%16) +
    32*g + (s%2)*16 + t/16%4*4

theorem pair (t s : Nat) (ht : t < 512) (hs : s < 4) :
    packed 224 t s = (index (t/64) s (t%64),off s (t%64)) := by
  have all : ∀ t : Fin 512,
      2*(((t.val >>> 1) &&& 224) ||| (15 &&& t.val)) = 2*(t.val%16 + 32*(t.val/64)) ∧
      32 ||| (2*(((t.val >>> 1) &&& 224) ||| (15 &&& t.val))) =
        2*(t.val%16 + 32*(t.val/64)+16) ∧ (48 &&& t.val) = 16*(t.val%64/16) := by
    decide +kernel
  obtain ⟨a,b,c⟩ := all ⟨t,ht⟩
  simp only at a b c
  rw [a] at b
  simp only [packed,b,a,c,index,off,bRow,Prod.mk.injEq,beq_iff_eq]
  constructor <;> split <;> omega

theorem returned (g limit t s : Nat) (hg : g ≤ 64) (ht : t < 512) (hs : s < 4) :
    let ix := packed 224 t s
    let r := t/64*32 + (if 2 ≤ s then 16 else 0) + t%16
    let q := expected g t s
    request (desc g limit) ix.1 ix.2 = (if 2*r < limit then some (4*q) else none) ∧
      64 ≤ q ∧ q+4 ≤ 4194304 := by
  rw [pair _ _ ht hs]
  have lo : (desc g limit).base%2^48 = 240+128*g := by simp only [desc]; omega
  have pitch : (desc g limit).base/2^48%16384 = 4096 := by simp only [desc]; omega
  have safe : (desc g limit).base%2^48 + (desc g limit).base/2^48%16384 * index (t/64) s (t%64) +
      off s (t%64) + 16 ≤ 2^48 := by
    rw [lo,pitch]
    unfold index off bRow
    omega
  have bound : (desc g limit).bound = limit := rfl
  simp [request,safe,bound,show (desc g limit).format = 0x20000 from rfl,guard]
  rw [lo,pitch]
  unfold expected index off bRow
  (repeat' split) <;> simp <;> omega

-- Negative control reproducing the projection compiled for just
-- 256 threads. The high half duplicates the low half.
theorem truncated :
    packed 96 256 0 = packed 96 0 0 ∧
    request (desc 0 256) (packed 96 256 0).1 (packed 96 256 0).2 = some 256 ∧
    request (desc 0 256) (packed 224 256 0).1 (packed 224 256 0).2 = none ∧
    request (desc 0 257) (packed 224 256 0).1 (packed 224 256 0).2 = some 1048832 := by
  decide +kernel

#print axioms returned
#print axioms truncated
end Hcu.Contiguous.BIndex
