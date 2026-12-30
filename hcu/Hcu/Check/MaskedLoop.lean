import Hcu.Reconstruct.Masked
import Hcu.ISA.PingPong
import Hcu.Sem.PingPong

/-!
Projection of one prefetch specialization. Offsets count bytes from the entry.
The omitted instructions must preserve s27, s69, s72, s73, s75 and the saved
branch mask. The prefetch subgraph must reconverge with a nonempty EXEC.
This is a conditional recurrence, not a decoder for all intervening words.
-/
namespace Hcu.Masked.Loop
open Hcu.PingPong (branch slice Schedule)

-- Assume full EXEC at the comparison and after the prefetch subgraph.
-- When look < K the saved mask is all ones. Therefore EXEC & ~saved
-- is zero exactly for that case. Track both forward and backward edges.
def route (ws : List Nat) (more : Bool) : Option (Nat × Nat × Nat) := do
  let start ← branch ws 0x9bc 0xbf85 (!more)
  let tail ← branch ws 0x122c 0xbf86 more
  let nextPC ← if tail == 0x940 then branch ws 0x9ac 0xbf88 false else some tail
  return (start, tail, nextPC)

def routes (ws : List Nat) : Bool :=
  route ws true == some (0x9c0,0x940,0x9b0) &&
  route ws false == some (0xb98,0x1230,0x1230)

-- Read the actual step, check the two uses of it and the initial lookahead.
def decode (ws : List Nat) : Option Nat := do
  let step ← ws[0x998/4]?
  guard (step < 32768 && slice ws 0x824 [0xb0480000 + step])
  guard (slice ws 0x7f0 [0xbec50081] && slice ws 0x838 [0xbec90080,0xbecb0080])
  guard (branch ws 0x93c 0xbf82 true == some 0x9b0)
  guard (slice ws 0x940 [0xbf8c0f70,0xbf8a0000])
  guard (slice ws 0x98c [0x81c94981,0x81c54581,0x8130ff48,step])
  guard (slice ws 0x9a4 [0xbecb0048,0xbec80030])
  guard (branch ws 0x9ac 0xbf88 true == some 0x1238)
  guard (slice ws 0x9b0 [0xbf041b48,0x85b080c1,0xbf031b48])
  guard (slice ws 0x9c8 [0x8e0c8e45,0x814c800c,0x810cff48,step])
  guard (slice ws 0xb9c [0x8f0c854b] && slice ws 0xcc4 [0x8e0c8e49])
  guard (slice ws 0x1224 [0xbf8f0000,0x89ea307e])
  guard (routes ws)
  return step

structure Regs where
  cur : Nat   -- s75
  look : Nat  -- s72
  src : Nat   -- s73
  dst : Nat   -- s69
  deriving DecidableEq, Repr

def bump (step : Nat) (r : Regs) : Regs :=
  ⟨r.look, (r.look + step) % 2^32, 1 - r.src, 1 - r.dst⟩

def header (step : Nat) : Nat → Regs
  | 0 => ⟨0, step, 0, 1⟩
  | g+1 => bump step (header step g)

theorem recurrence (g : Nat) (small : 128*(g+1) < 2^31) :
    header 128 g = ⟨128*g, 128*(g+1), g%2, (g+1)%2⟩ := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [header,ih (by omega)]
    unfold bump
    simp only [Nat.mod_eq_of_lt (by omega : 128*(g+1)+128 < 2^32)]
    congr 1 <;> omega

-- For full K tiles the signed comparisons agree with Nat comparisons.
-- The branch at 0x9bc skips prefetch on the last trip. The branch at
-- 0x122c returns to the update iff the saved comparison mask is all ones.
def Invariant (step n g : Nat) : Prop :=
  let r := header step g
  r.cur = 128*g ∧ r.look = r.cur+128 ∧ r.look < 2^31 ∧
  (r.look < 128*n ↔ g+1 < n) ∧ (r.look ≥ 128*n ↔ g+1 = n) ∧
  (r.look < 128*n → r.look+step ≤ 128*n) ∧
  r.src = g%2 ∧ r.dst = (g+1)%2 ∧ r.src ≠ r.dst ∧
  (∀ i, i < 8192 → 16384*r.src + 2*i + 2 ≤ 32768 ∧
                    16384*r.dst + 2*i + 2 ≤ 32768)

theorem inv (n g : Nat) (small : 128*n < 2^31) (valid : g < n) : Invariant 128 n g := by
  unfold Invariant
  rw [recurrence g (by omega)]
  dsimp
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,rfl,rfl,by omega,?_⟩
  intro i hi
  omega

-- A header is reachable by the projected transitions only while g < n.
-- Check the extracted PCs against the recurrence, including the drain.
def Control (ws : List Nat) (step n g : Nat) : Prop :=
  let r := header step g
  route ws (decide (r.look < 128*n)) =
    some (if g+1 < n then (0x9c0,0x940,0x9b0) else (0xb98,0x1230,0x1230))

theorem control {ws : List Nat} (both : routes ws = true)
    (n g : Nat) (small : 128*n < 2^31) (valid : g < n) : Control ws 128 n g := by
  simp only [routes, Bool.and_eq_true, beq_iff_eq] at both
  unfold Control
  dsimp only
  rw [recurrence g (by omega)]
  dsimp only
  split
  · rw [decide_eq_true (by omega : 128*(g+1) < 128*n)]
    exact both.1
  · rw [decide_eq_false (by omega : ¬ 128*(g+1) < 128*n)]
    exact both.2

-- Ideal arithmetic only. The increasing global K prefix is reconstructed
-- after *every* iteration, even though each fragment has a permuted K order.
def accumulate (term : Nat → Int) (init : Int) : Nat → Int
  | 0 => init
  | n+1 => accumulate term init n +
    ((List.range 128).map fun i => term (128*n + logicalK i)).sum

theorem prefixSum (term : Nat → Int) (init : Int) (n : Nat) :
    accumulate term init n = init + ((List.range (128*n)).map term).sum := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate, reassemble (fun i => term (128*n+i)), ih,
        Nat.mul_succ, List.range_add, List.map_append, List.sum_append,
        List.map_map, Int.add_assoc]
    rfl

def body (ws : List Nat) := (ws.drop (0xbb8/4)).take ((0x1224-0xbb8)/4)

-- Timing and the LDS read-from rule stay explicit premises. Schedule is
-- instantiated separately for each word and producer/consumer combination.
def Certified (ws : List Nat) (ins : List (List Nat)) : Prop :=
  Slice (body ws) ins ∧
  ∃ step, decode ws = some step ∧ step = 128 ∧
    (∀ n g, 128*n < 2^31 → g < n → Invariant step n g) ∧
    (∀ n g, 128*n < 2^31 → g < n → Control ws step n g) ∧
    (∀ n g (s : Schedule n), g < n →
      (∀ h, g < h → h < n → 128*n < 2^31 →
       (header step g).src = (header step h).src → s.done g < s.write h) ∧
      (∀ w, PingPong.Latest s g w → w = g)) ∧
    ∀ (term : Nat → Int) (init : Int) (n : Nat),
      accumulate term init n = init + ((List.range (128*n)).map term).sum

theorem certify {ws : List Nat} {ins : List (List Nat)}
    (ctrl : decode ws = some 128) (both : routes ws = true)
    (core : Slice (body ws) ins) : Certified ws ins := by
  refine ⟨core,128,ctrl,rfl,inv,control both,?_,prefixSum⟩
  intro n g s hg
  refine ⟨?_, fun _ hw => PingPong.source s hg hw⟩
  intro h lt hh small eq
  rw [recurrence g (by omega), recurrence h (by omega)] at eq
  exact PingPong.reuse s lt hh eq

end Hcu.Masked.Loop
