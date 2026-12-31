import Hcu.Gfx.State

/-! Arithmetic at the failure sites, shared by several upstream variants.
No pointer in this model is dereferenced. Offsets are in elements until
the final multiply. The control uses the actual 64-bit launch extent. -/
namespace Hcu.Preflight.Offsets
open Hcu.Gfx

def word (i : Int) : Int := sign (bits i)
def narrow (base : Nat) (index : Int) := bits (base + 4 * word index) W
def backward (stride : Nat) := word (-128 * (stride : Int))

theorem exact (i : Int) (a : -(2^31) ≤ i) (b : i < 2^31) : word i = i := by
  unfold word sign bits U
  split <;> omega

theorem exactBack (s : Nat) : backward s = -128 * (s : Int) ↔ s ≤ 2^24 := by
  constructor
  · unfold backward word sign bits U
    split <;> omega
  · intro h
    exact exact _ (by omega) (by omega)

theorem exactIndex (base count i : Nat) (len : count ≤ 2^31) (h : i < count)
    (mem : base+4*count ≤ W) :
    narrow base i = base+4*i ∧ base ≤ narrow base i ∧ narrow base i + 4 ≤ base+4*count := by
  unfold narrow
  rw [exact _ (by omega) (by omega)]
  unfold bits
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

-- #3162: varlen dPsum is head-major with a padded pitch, forward and
-- backward LSE use the batch/head product. Handles the read at q=65472.
def dpsumPitch := 2147483520 + 128 * 1
def lseRow (q : Nat) := (1*32768+0)*65536+q

theorem issue3162 :
    2*dpsumPitch = 2^32 ∧
    narrow 17592186044416 dpsumPitch = 17592186044416 - 2^33 ∧
    narrow 32768 (lseRow 0) = 18446744065119649792 ∧
    32768+4*lseRow 0 = 8589967360 ∧
    narrow 32768 (lseRow 65472) = 18446744065119911680 ∧
    32768+4*lseRow 65472 = 8590229248 := by decide +kernel

-- Negating *after* multiplying the 128-row step does not fix the
-- truncation. A two-byte element turns the sign error into 8 GiB.
theorem issue3096 :
    backward (2^24+8) = 2^31-1024 ∧
    2*(128*((2 : Int)^24+8)+backward (2^24+8)) = 2^33 ∧
    backward (2^24) = -(2^31) := by decide +kernel

def scheduler := 2164802*992+2*31+2
theorem batchOverflow :
    scheduler = 2^31 ∧ word scheduler < 2147483585 ∧
    ¬scheduler < 2147483585 ∧ 2164802*992 < 2147483585 := by decide +kernel

-- One-past failures occur with entirely small, representable indices.
def slot (base count i : Nat) : Option Nat :=
  if i < count then some (base+4*i) else none

theorem slotBounds {base count i addr : Nat} (h : slot base count i = some addr) :
    i < count ∧ base ≤ addr ∧ addr+4 ≤ base+count*4 := by
  unfold slot at h
  split at h <;> simp_all <;> omega

theorem issue3190 :
    24576+4*1 = 24580 ∧ slot 24576 (1*1*1) 1 = none ∧
    slot 24576 (1*1*1) 0 = some 24576 := by decide +kernel

theorem issue3097 :
    2 < 4 ∧ 4096+4*2 = 4104 ∧ slot 4096 2 2 = none ∧
    16384+3*16384*2 = 114688 := by decide +kernel

def row (base pad used i : Nat) : Option Nat :=
  if pad+i < used then some (base+(pad+i)*256) else none

theorem rowBounds {base pad used i addr : Nat} (h : row base pad used i = some addr) :
    pad+i < used ∧ base ≤ addr ∧ addr+256 ≤ base+used*256 := by
  unfold row at h
  split at h <;> simp_all <;> omega

theorem issue3075 :
    128%128 = 0 ∧ 64%64 = 0 ∧ 48 < 64 ∧
    4096+(31+48)*256 = 24320 ∧ 4096+64*256 = 20480 ∧
    row 4096 31 64 48 = none ∧ row 4096 31 64 32 = some 20224 := by decide +kernel

theorem seqUsed :
    1 < 128 ∧ row 4096 0 128 1 = some 4352 ∧ row 4096 0 1 1 = none := by decide +kernel

-- Block-local clipping also applies to the FP8 variants. Only the
-- two-byte D layout and the adjacent group are modeled here.
def dest (m g i : Nat) := 268435456 + (g*m+i)*8192

theorem groupTail :
    dest 208 0 (128+80) = 270139392 ∧ dest 208 1 0 = 270139392 ∧
    dest 200 0 (128+72) = 270073856 ∧ dest 200 1 0 = 270073856 := by decide +kernel

theorem clipped {m g h i j : Nat} (a : g < h) (b : i < m) :
    dest m g i < dest m h j := by
  have := Nat.mul_le_mul_right m a
  rw [Nat.succ_mul] at this
  unfold dest
  omega

end Hcu.Preflight.Offsets

namespace Hcu.Preflight.Dispatch

-- Compare the two causal bias expressions after multiplication by
-- softmax_scale. Uses integer units of slope. The shift is row-constant.
theorem issue3001 (diag col slope : Int) :
    slope*col - -(slope*(diag-col)) = slope*diag ∧
    (0 < slope → 0 < slope*31 ∧ -(slope*(31-31)) = 0) := by
  rw [Int.mul_sub]
  omega

-- Avoid truncated subtraction for right-aligned non-square attention.
def window (q k left right i j : Nat) : Prop :=
  i < q ∧ j < k ∧ i+k ≤ j+q+left ∧ j+q ≤ i+k+right

theorem windowCap (q k l r i j : Nat) :
    window q k l (min r q) i j ↔ window q k l r i j := by unfold window; omega

theorem windowRight :
    (∀ i j, window 256 16 16 200 i j ↔ i < 256 ∧ j < 16 ∧ j+40 ≤ i) ∧
    window 256 16 16 200 127 15 ∧
    (∀ i j, i < 128 → ¬window 256 16 16 16 i j) := by
  unfold window
  refine ⟨?_,?_,?_⟩ <;> intros <;> omega

def appendAt (cap old fresh i : Nat) : Option Nat :=
  if old+fresh ≤ cap ∧ i < fresh then some (old+i) else none

theorem safeAppend {cap old fresh i j} (h : appendAt cap old fresh i = some j) :
    old ≤ j ∧ j < cap := by
  unfold appendAt at h
  split at h <;> simp_all <;> omega

theorem overCapacity : 8 < 16 ∧ ¬8 < 8 ∧ appendAt 8 0 16 8 = none := by decide +kernel

def appendCount (q fresh : Nat) := if q = 0 then 0 else fresh

theorem issue3136 :
    appendCount 0 4 = 0 ∧ ∀ i, i < 4 → appendAt 4 0 4 i = some i := by
  refine ⟨rfl,?_⟩
  intro i h
  simp [appendAt,h]

-- Make no-work and direct-copy paths distinct. In particular, a missing
-- split is not a defined result and a single split still requires a store.
def combine (n : Nat) : Option Bool := if n = 0 then none else some (decide (2 ≤ n))
theorem oneSplit : ¬2 ≤ (1 : Nat) ∧ combine 1 = some false ∧
    combine 0 = none ∧ combine 2 = some true := by decide +kernel

def perUnit (total sm : Nat) := (total+sm-1)/sm
def splitCount (total sm blocks : Nat) : Option Nat :=
  let n := perUnit total sm
  if n = 0 then none else some ((blocks+n-1)/n)

theorem issue3184 : perUnit (1*((0+63)/64)) 1 = 0 ∧ splitCount 0 1 0 = none ∧
    splitCount 1 1 1 = some 1 := by decide +kernel

theorem defined (total sm blocks : Nat) (s : 0 < sm) :
    splitCount total sm blocks = none ↔ total = 0 := by
  have h : perUnit total sm = 0 ↔ total = 0 := by
    unfold perUnit
    rw [Nat.div_eq_zero_iff_lt s]
    omega
  simp [splitCount,h]

end Hcu.Preflight.Dispatch

namespace Hcu.Preflight.Offsets
open Hcu.Gfx

-- Match examples/protocol/offsets.hip. Each row is the narrow address,
-- wide control, signed byte step as bits, and the two guard bits.
def trace (t : Nat) : List Nat :=
  let (base,j,len) :=
    if t < 16 then (32768,lseRow (t*65472),65536)
    else if t < 32 then (17592186044416,2147483520+97+t,128)
    else if t < 48 then (4096,2164802*992+32+(t-32)*4,2147483585)
    else (24576,t-48,1)
  [narrow base j,base+4*j,bits (backward (2^24-32+t)*2) W,
   if word j < (len : Int) then 1 else 0, if j < len then 1 else 0]

end Hcu.Preflight.Offsets

namespace Hcu.Preflight.Dispatch

def padded (n : Nat) := (n+3)/4*4

theorem exactExtent (n : Nat) : (∀ i, i < padded n → i < n) ↔ n%4 = 0 := by
  unfold padded
  constructor
  · intro h
    specialize h n
    omega
  · intros
    omega

-- +/- infinity in the scale word poisons the zero-filled dot product.
-- The payload and sign of a resulting NaN are not specified here.
def zeroProduct (w : Nat) : Option Nat :=
  if w%2^31 < 0x7f800000 then some 0 else none

theorem poison :
    padded 1 = 4 ∧ 4*(padded 1-1) = 12 ∧ zeroProduct 0x7f800000 = none ∧
    zeroProduct 0xff800000 = none ∧ zeroProduct 0x3f800000 = some 0 := by decide +kernel

-- Project #3193 onto the last unsatisfied dependencies at a wrap of O.
-- A leader passed O, peers may lag. There is no PTX scheduling premise
-- about actual gfx938 waves in this abstract three-party transition system.
structure Cut where
  peers : Bool
  wrapped : Bool
  sentQ : Bool
  done : Bool
  deriving DecidableEq

def next (joined : Bool) (s : Cut) : List Cut :=
  (if !s.peers && !s.wrapped then [{s with peers := true}] else []) ++
  (if !s.wrapped && (!joined || s.peers) then [{s with wrapped := true}] else []) ++
  (if s.peers && !s.sentQ then [{s with sentQ := true}] else []) ++
  (if s.sentQ && s.wrapped && !s.done then [{s with done := true}] else [])

theorem issue3193 :
    let atWait : Cut := ⟨false,false,false,false⟩
    let stuck : Cut := ⟨false,true,false,false⟩
    stuck ∈ next false atWait ∧ ¬stuck.done ∧ next false stuck = [] ∧
    stuck ∉ next true atWait := by decide +kernel

theorem joinProgress (s : Cut) (inv : s.wrapped → s.peers) (live : ¬s.done) :
    next true s ≠ [] ∧ ∀ t ∈ next true s, t.wrapped → t.peers := by
  obtain ⟨p,w,q,d⟩ := s
  cases p <;> cases w <;> cases q <;> cases d <;> simp_all [next]

end Hcu.Preflight.Dispatch
