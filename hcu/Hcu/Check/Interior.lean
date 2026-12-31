import Hcu.Check.Contiguous
import Hcu.Check.MaskedGrid

namespace Hcu.Contiguous.Interior
open Hcu.Attention.Raw Hcu.Masked.Grid

-- Live-ins are the unshifted pointer s24:s25, scalar indices
-- s2,s3,s4, strides s32,s33 (in elements), and v246 = threadIdx.x.
-- s12:s13 is advanced by 32*ld BYTES halfway through the store sequence.
def header (c : Code) : Bool :=
  c[7]? == some 0x7fec0300 &&
  (c.extract 521 525 == #[0xbe8c0018,0xbe8d0019,0xbe8e00c2,two 0xbe8f00ff 0x20000]) &&
  c[529]? == some (two 0x924603ff 256) &&
  (c.extract 535 540 == #[0x96452046,0x92442046,0x8ec48144,0x800c440c,0x820d450d]) &&
  (c.extract 545 550 == #[0x96452104,0x92442104,0x8ec48144,0x800c440c,0x820d450d]) &&
  (c.extract 1699 1701 == #[two 0x7ff602ff 0x7fff0000,two 0x7ff802ff 32767]) &&
  (c.extract 2341 2374 == #[
    0x2701ecbf,0x2103ec86,0x2709008f,0x210b0084,0x270d0280,two 0xbeb600ff 128,
    two 0xd2850086 0x30c36,0x25010880,0x33010d80,0x210d0280,0xbeb600a0,
    two 0xd2850086 0x30c36,0x25030a80,0x33030d81,0x922c2288,0x922d2290,
    0x922e2298,0x92182088,0x92192090,0x921a2098,two 0xd2850082 0x4581,
    two 0xd2850083 0x4181,two 0x923602ff 256,0x33010036,two 0x923803ff 256,
    0x33030238,two 0xd1fe0086 0x2070183,0x7f0e0218,0x7f100219,0x7f12021a,
    0x330f0d87,0x33110d88,0x33130d89]) &&
  (c.extract 2498 2505 == c.extract 2367 2374) &&
  (c.extract 2505 2508 == #[0x9236a020,0x800c360c,0x820d800d])

def pc (r : Nat) := 2374 + 134*(r/64) + 8*(r%64/4) + r%4

def instruction (c : Code) (r : Nat) :=
  let k := pc r
  let i := 1701+5*r
  (c.extract i (i+5) == #[
    two 0xd0480062 (0x20100+513*r), two 0xd1c800fd (0x2052100+r),
    two 0xd1ff00fd (0x7f3fb00+r),two (0xd1000000+r) 0x18bf7fd,0x20000090+131584*r]) &&
  (r%64/4 == 0 || c[k-4]? == some (two (0xd1196a86+r%4) (0x14186+r%4))) &&
  c[k]? == some (two 0xe0681000 (0x80030086 + 256*r + r%4))

def check (c : Code) := header c && (List.range 128).all (instruction c)

-- For RNE, ordered values use the low bit retained at position 16
-- as tie breaker. The unordered branch selects 0x7fff0000 prior to shift.
def pack (bits : Nat) (unordered : Bool) :=
  (if unordered then 0x7fff0000 else
    (bits + ((bits/65536)%2) + 32767)%2^32) / 65536

def idx (t r : Nat) := 32*(t/64) + t%64/16 + 4*(r%4) + 16*(r/64)
def col (t r : Nat) := t%16 + 16*(r%64/4)
def owner (i j : Nat) := 64*(i/32)+16*(i%4)+j%16
def source (i j : Nat) := 64*(i%32/16)+4*(j/16)+i%16/4

theorem inverse (t r : Nat) (ht : t < 512) (hr : r < 128) :
    idx t r < 256 ∧ col t r < 256 ∧ owner (idx t r) (col t r) = t ∧
    source (idx t r) (col t r) = r := by
  unfold owner source idx col
  omega

theorem onto (i j : Nat) (hi : i < 256) (hj : j < 256) :
    owner i j < 512 ∧ source i j < 128 ∧ idx (owner i j) (source i j) = i ∧
    col (owner i j) (source i j) = j := by
  have a : owner i j / 64 = i/32 := by unfold owner; omega
  have b : owner i j % 64 / 16 = i%4 := by unfold owner; omega
  have c : source i j / 64 = i%32/16 := by unfold source; omega
  have d : source i j % 4 = i%16/4 := by unfold source; omega
  have e : source i j % 64 / 4 = j/16 := by unfold source; omega
  have f : owner i j % 16 = j%16 := by unfold owner; omega
  unfold idx col
  rw [a,b,c,d,e,f]
  unfold owner source
  omega

-- Descriptor and vector offsets use different units. s24:s25 already
-- points at D. Parameter group is s4*s33 in elements.
def desc (base group y ld r : Nat) :=
  base + 2*((256*y)*ld) + 2*group + r/64*(32*ld)

def voff (x ld t r : Nat) :=
  2*((t%64/16+32*(t/64))*ld + (256*x+t%16)) +
    r%4*(8*ld) + r%64/4*32

def linear (base group x y ld i j : Nat) :=
  base + 2*(group + (256*y+i)*ld + (256*x+j))

theorem address (base group x y ld t r : Nat) :
    desc base group y ld r + voff x ld t r =
    linear base group x y ld (idx t r) (col t r) := by
  unfold desc voff linear idx col
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  grind

theorem limits (x ld t r : Nat) (pitch : 256*x+256 ≤ ld) (span : 512*ld ≤ 4294967294)
    (ht : t < 512) (hr : r < 128) : voff x ld t r + 2 ≤ 4294967294 := by
  have small : (t%64/16+32*(t/64))*ld ≤ 227*ld :=
    Nat.mul_le_mul_right ld (by omega)
  have lanes : r%4*(8*ld) ≤ 3*(8*ld) := Nat.mul_le_mul_right _ (by omega)
  unfold voff
  omega

theorem different (b g x y ld i j u v : Nat) (pitch : 256*x+256 ≤ ld)
    (hj : j < 256) (hv : v < 256)
    (overlap : linear b g x y ld i j < linear b g x y ld u v + 2)
    (other : linear b g x y ld u v < linear b g x y ld i j + 2) :
    i = u ∧ j = v := by
  unfold linear at *
  rcases Nat.lt_trichotomy i u with h | h | h
  · have step : (256*y+i+1)*ld ≤ (256*y+u)*ld := Nat.mul_le_mul_right ld (by omega)
    rw [Nat.succ_mul] at step
    omega
  · subst u; omega
  have step : (256*y+u+1)*ld ≤ (256*y+i)*ld := Nat.mul_le_mul_right ld (by omega)
  rw [Nat.succ_mul] at step
  omega

def location (base group x y ld t r : Nat) := desc base group y ld r + voff x ld t r

def Stores (c : Code) :=
  header c = true ∧
  (∀ i j, i < 256 → j < 256 →
    owner i j < 512 ∧ source i j < 128 ∧ instruction c (source i j) = true ∧
    ∀ b g x y ld, location b g x y ld (owner i j) (source i j) = linear b g x y ld i j) ∧
  (∀ word, pack word true = 0x7fff ∧
    (word < 0xff800000 → pack word false = nearestEven word)) ∧
  ∀ b g x y ld, 256*y < 2^32 → 256*x+256 ≤ ld → 512*ld ≤ 4294967294 →
    b + 2*(g + (256*y+256)*ld) ≤ 2^64 →
    ∀ t r, t < 512 → r < 128 →
    let a := location b g x y ld t r
    instruction c r = true ∧ pc r < 2632 ∧ voff x ld t r+2 ≤ 4294967294 ∧
    b ≤ a ∧ a+2 ≤ b + 2*(g + (256*y+256)*ld) ∧ a+2 ≤ 2^64 ∧
    ∀ t' r', t' < 512 → r' < 128 →
    let z := location b g x y ld t' r'
    a < z+2 → z < a+2 → t = t' ∧ r = r'

theorem stores {c} (yes : check c = true) : Stores c := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at yes
  refine ⟨yes.1,?_,fun word => ⟨by simp [pack],epilogue_ok word⟩,?_⟩
  · intro i j hi hj
    obtain ⟨ht,hr,rows,cols⟩ := onto i j hi hj
    refine ⟨ht,hr,yes.2 _ hr,?_⟩
    intro b g x y ld
    rw [location,address,rows,cols]
  intro b g x y ld _ pitch span endAddr t r ht hr a
  obtain ⟨hi,hj,ot,sr⟩ := inverse t r ht hr
  have addr : a = linear b g x y ld (idx t r) (col t r) := address _ _ _ _ _ _ _
  have bound : a+2 ≤ b + 2*(g+(256*y+256)*ld) := by
    have step : (256*y+idx t r+1)*ld ≤ (256*y+256)*ld :=
      Nat.mul_le_mul_right ld (by omega)
    rw [Nat.succ_mul] at step
    rw [addr,linear]
    omega
  refine ⟨yes.2 _ hr,by unfold pc; omega,limits _ _ _ _ pitch span ht hr,
    by rw [addr,linear]; omega,bound,Nat.le_trans bound endAddr,?_⟩
  intro t' r' ht' hr' z h1 h2
  obtain ⟨_,hj',ot',sr'⟩ := inverse t' r' ht' hr'
  have ad : z = linear b g x y ld (idx t' r') (col t' r') := address _ _ _ _ _ _ _
  rw [addr,ad] at h1 h2
  obtain ⟨hrow,hcol⟩ := different _ _ _ _ _ _ _ _ _ pitch hj hj' h1 h2
  rw [hrow,hcol] at ot sr
  exact ⟨ot.symm.trans ot',sr.symm.trans sr'⟩


-- Distinct logical tiles of the same output matrix cannot overlap.
-- Host dispatch uniqueness and different group intervals are separate.
theorem tileDisjoint {b g ld x y x' y' t r t' r' : Nat}
    (pitch : 256*x+256 ≤ ld) (pitch' : 256*x'+256 ≤ ld)
    (ht : t < 512) (hr : r < 128) (ht' : t' < 512) (hr' : r' < 128)
    (a : location b g x y ld t r < location b g x' y' ld t' r' + 2)
    (z : location b g x' y' ld t' r' < location b g x y ld t r + 2) :
    x = x' ∧ y = y' ∧ t = t' ∧ r = r' := by
  obtain ⟨hi,hj,ot,sr⟩ := inverse t r ht hr
  obtain ⟨hu,hv,ot',sr'⟩ := inverse t' r' ht' hr'
  simp only [location,address,linear] at a z
  have rows : 256*y+idx t r = 256*y'+idx t' r' := by
    rcases Nat.lt_trichotomy (256*y+idx t r) (256*y'+idx t' r') with h|h|h
    · have step := Nat.mul_le_mul_right ld (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at step
      omega
    · exact h
    have step := Nat.mul_le_mul_right ld (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at step
    omega
  rw [rows] at a z
  have i : idx t r = idx t' r' := by omega
  have j : col t r = col t' r' := by omega
  rw [i,j] at ot sr
  exact ⟨by omega,by omega,ot.symm.trans ot',sr.symm.trans sr'⟩

#print axioms stores
#print axioms tileDisjoint
end Hcu.Contiguous.Interior
