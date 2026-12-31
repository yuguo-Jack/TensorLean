import Hcu.Gfx.State

/-! Portable host/offset obligations extracted from individual disproofs.
These are executable guard models, independent of an HCU binary. -/
namespace Hcu.Preflight
open Hcu.Gfx

-- A masked score is -infinity, the shift is finite. The device probe
-- tests the special cases separately from ordinary finite accuracy.
inductive Masked | nan | zero | posInf deriving DecidableEq, Repr

def weight (flush : Bool) (scale : Nat) : Masked :=
  let magnitude := scale % 2^31
  if magnitude = 0 ∨ (flush ∧ magnitude < 2^23) then .nan
  else if scale ≥ 2^31 then .posInf else .zero

theorem masked_flips_posInf_neg_scale_issue3191 :
    ∀ flush, weight flush 0xbf800000 = .posInf ∧ weight flush 0 = .nan := by
  decide +kernel

theorem safeScale (w : Nat) (finite : w%2^31 < 0x7f800000) :
    (∀ flush, weight flush w = .zero) ↔ 0x00800000 ≤ w ∧ w < 0x7f800000 := by
  constructor
  · intro h
    specialize h true
    simp only [weight,true_and] at h
    split at h
    · contradiction
    split at h
    · contradiction
    omega
  · rintro ⟨a,b⟩ f
    simp only [weight]
    rw [Nat.mod_eq_of_lt (by omega : w < 2^31)]
    split
    · omega
    split <;> first | rfl | omega

-- One block per 128 keys. The empty case must take a separate path;
-- this guard does not claim a skipped launch already cleared gradients.
def blocks (k : Nat) := k/128 + if k%128 = 0 then 0 else 1

def bwd (q k d ptr : Nat) : Option Nat :=
  if q = 0 ∨ k = 0 ∨ d = 0 ∨ ptr = 0 then none else some (blocks k)

theorem launch {q k d ptr grid} (ok : bwd q k d ptr = some grid) :
    0 < q ∧ 0 < d ∧ 0 < ptr ∧ 0 < grid ∧
    (grid-1)*128 < k ∧ k ≤ grid*128 := by
  unfold bwd at ok
  split at ok
  · contradiction
  simp only [Option.some.injEq,blocks] at ok
  split at ok <;> omega

theorem emptyInputs :
    0 < 4 ∧ blocks 0 = 0 ∧ bwd 4 0 128 4096 = none ∧
    16 * 1 * 0 = 0 ∧ bwd 16 128 0 0 = none := by decide +kernel

-- FA3 #3104. B=2, H=1, Dv=4, two splits, one live query per batch.
-- seqused alone must not discard the batch stride when cu_seqlens is null.
def lse (base stride batch row : Nat) := base+4*(batch*stride+row)

theorem issue3104 :
    lse 16384 0 0 0 = 16384 ∧ lse 16384 0 1 0 = 16384 ∧
    lse 16384 1 0 0 ≠ lse 16384 1 1 0 := by decide +kernel

theorem oneWriter {b c stride i j base : Nat} (hi : i < stride) (hj : j < stride)
    (hit : lse base stride b i = lse base stride c j) : b = c ∧ i = j := by
  have eq : b*stride+i = c*stride+j := by unfold lse at hit; omega
  have quotient (x r : Nat) (h : r < stride) : (x*stride+r)/stride = x := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < stride),
      Nat.div_eq_of_lt h,Nat.zero_add]
  have same := congrArg (· / stride) eq
  rw [quotient b i hi,quotient c j hj] at same
  subst c
  exact ⟨rfl,by omega⟩

-- A zero-work atom is permitted exactly one past the end of the
-- metadata. A lookup at that atom is not permitted.
def context (base batches atom : Nat) : Option Nat :=
  if atom < batches then some (base + 4*atom) else none

theorem inRange {base batches atom addr}
    (hit : context base batches atom = some addr) :
    base ≤ addr ∧ addr+4 ≤ base+4*batches := by
  simp only [context] at hit
  split at hit
  · simp only [Option.some.injEq] at hit; omega
  contradiction

theorem zeroContext (base batches : Nat) :
    context base batches batches = none ∧ base+4*batches+4 > base+4*batches := by
  simp [context]

-- FA3 paged KV. Reconstruct the bad signed 32-bit ceil-div then
-- sign-extend the page index. The replacement subtracts before division.
def wrappedLast (n : Nat) : Nat :=
  bits (4096 + 4*((sign ((n+175)%U)).tdiv 176 - 1)) W

def lastPage (n : Nat) : Option Nat :=
  if n = 0 then none else some (4096+4*((n-1)/176))

theorem pagedOverflow :
    12201611*176 < 2^31 ∧
    wrappedLast (12201611*176) = 18446744073660749264 ∧
    lastPage (12201611*176) = some (4096+4*12201610) ∧
    wrappedLast 0 = 4092 ∧ lastPage 0 = none := by decide +kernel

theorem pagedFits {n addr pages : Nat} (cap : n ≤ 176*pages)
    (size : 4096+4*pages ≤ W) (hit : lastPage n = some addr) :
    0 < n ∧ 4096 ≤ addr ∧ addr+4 ≤ 4096+4*pages ∧ addr+4 ≤ W := by
  unfold lastPage at hit
  split at hit
  · contradiction
  simp only [Option.some.injEq] at hit
  omega

-- #476. Preserve the old output when the API selects accumulation.
def finish (accumulate : Bool) (old dot : Int) :=
  if accumulate then old+dot else dot

theorem issue476 (old dot : Int) :
    finish true old dot = finish false old dot ↔ old = 0 := by
  simp [finish]
  omega

end Hcu.Preflight
