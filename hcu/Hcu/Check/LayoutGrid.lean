import Hcu.Check.Layout

/-! Source-level address obligations for examples/layout/layout.hip.
Each access is to one 32-bit word. No implicit vector-alignment
precondition is added. Byte ranges are half open. -/
namespace Hcu.Layout.Grid

structure Config where
  g : Nat
  m : Nat
  k : Nat
  pack : Bool
  transpose : Bool
  src : Nat
  dst : Nat

variable (a : Config)
def chunks := if a.pack then (a.k+3)/4 else a.k
def pitch := if a.transpose then stride a.m else a.m
def jobs := a.g * chunks a * a.m
def blocks := (jobs a+127)/128
def inputs := a.g * a.m * a.k
def outputs := a.g * chunks a * pitch a

structure Valid : Prop where
  groups : 0 < a.g
  rows : 0 < a.m
  cols : 0 < a.k
  single : a.transpose = false → a.g = 1
  size : blocks a ≤ 0x7fffffff
  srcAligned : a.src%4 = 0
  dstAligned : a.dst%4 = 0
  srcFits : a.src + 4*inputs a ≤ 2^64
  dstFits : a.dst + 4*outputs a ≤ 2^64
  separate : a.src + 4*inputs a ≤ a.dst ∨ a.dst + 4*outputs a ≤ a.src

structure Site where
  group : Nat
  row : Nat
  col : Nat
  deriving DecidableEq

def Active (s : Site) := s.group < a.g ∧ s.row < a.m ∧ s.col < chunks a
def work (s : Site) := linear a.m (linear (chunks a) s.group s.col) s.row
def site (t : Nat) : Site := ⟨t/a.m/chunks a,t%a.m,t/a.m%chunks a⟩
def target (s : Site) := linear (pitch a) (linear (chunks a) s.group s.col) s.row
def source (s : Site) (j : Nat) :=
  if a.transpose then linear a.k (linear a.m s.group s.row) j
  else linear a.m j s.row
def address (base index : Nat) := (base + 4*index) % 2^64

private theorem limit {r c n m : Nat} (x : r < n) (y : c < m) :
    linear m r c < n*m := by
  have b := Nat.mul_le_mul_right m x
  rw [Nat.succ_mul] at b
  unfold linear
  omega

theorem issue {s} (h : Active a s) :
    work a s < jobs a ∧ work a s / 128 < blocks a ∧ site a (work a s) = s := by
  have small := limit (limit h.1 h.2.2) h.2.1
  refine ⟨small,?_,?_⟩
  · unfold blocks jobs work; omega
  obtain ⟨x,y⟩ := inverse (r := linear (chunks a) s.group s.col) h.2.1
  obtain ⟨g,c⟩ := inverse (r := s.group) h.2.2
  simp only [site,work,x,y,g,c]

theorem issued (ok : Valid a) {t} (ht : t < jobs a) :
    Active a (site a t) ∧ work a (site a t) = t := by
  have ch : 0 < chunks a := by have := ok.cols; unfold chunks; split <;> omega
  have b := (Nat.div_lt_iff_lt_mul ok.rows).mpr ht
  have g := (Nat.div_lt_iff_lt_mul ch).mpr b
  refine ⟨⟨g,Nat.mod_lt _ ok.rows,Nat.mod_lt _ ch⟩,?_⟩
  simp only [work,site,linear,Nat.div_add_mod']

theorem fits {base n i : Nat} (h : i < n)
    (lim : base + 4*n ≤ 2^64) (aligned : base%4 = 0) :
    address base i = base + 4*i ∧ address base i % 4 = 0 ∧
    base ≤ address base i ∧ address base i + 4 ≤ base + 4*n := by
  unfold address
  rw [Nat.mod_eq_of_lt (by omega : base + 4*i < 2^64)]
  omega

theorem paddedRow : a.m ≤ pitch a := by unfold pitch stride; split <;> omega

theorem output {s} (h : Active a s) : target a s < outputs a :=
  limit (limit h.1 h.2.2) (Nat.lt_of_lt_of_le h.2.1 (paddedRow a))

theorem input (ok : Valid a) {s} (h : Active a s) {j} (hj : j < a.k) :
    source a s j < inputs a := by
  unfold source inputs
  split
  · exact limit (limit h.1 h.2.1) hj
  · rename_i no
    rw [ok.single (by simpa using no),Nat.one_mul,Nat.mul_comm a.m a.k]
    exact limit hj h.2.1

theorem writeUnique (ok : Valid a) {s t} (hs : Active a s) (ht : Active a t)
    {x y : Nat} (hx : x < 4) (hy : y < 4)
    (eq : address a.dst (target a s) + x = address a.dst (target a t) + y) :
    s = t ∧ x = y := by
  rw [(fits (output a hs) ok.dstFits ok.dstAligned).1,
      (fits (output a ht) ok.dstFits ok.dstAligned).1] at eq
  have same : target a s = target a t := by omega
  have get (z : Site) (h : Active a z) :
      (Site.mk (target a z / pitch a / chunks a) (target a z % pitch a)
        (target a z / pitch a % chunks a)) = z := by
    obtain ⟨lo,hi⟩ := inverse (r := linear (chunks a) z.group z.col)
      (Nat.lt_of_lt_of_le h.2.1 (paddedRow a))
    obtain ⟨g,c⟩ := inverse (r := z.group) h.2.2
    simp only [target,lo,hi,g,c]
  have back := get s hs
  rw [same,get t ht] at back
  exact ⟨back.symm,by omega⟩

theorem readWrite (ok : Valid a) {s t} (hs : Active a s) (ht : Active a t)
    {j} (hj : j < a.k) :
    address a.src (source a s j) + 4 ≤ address a.dst (target a t) ∨
    address a.dst (target a t) + 4 ≤ address a.src (source a s j) := by
  obtain ⟨_,_,l,r⟩ := fits (input a ok hs hj) ok.srcFits ok.srcAligned
  obtain ⟨_,_,x,y⟩ := fits (output a ht) ok.dstFits ok.dstAligned
  have := ok.separate
  omega

-- The 32-bit products alias lower words. The scalar addresses of the
-- same valid sites in our 64-bit source model do not. No 16 GiB buffers
-- need to be allocated to test this property.
def pack490 : Config := ⟨1,9523212,453,true,false,4096,2^44⟩
def transpose490 : Config := ⟨1,134217732,32,false,true,4096,2^44⟩

theorem sitesAllowed : Valid pack490 ∧ Valid transpose490 := by
  constructor <;> constructor <;> decide +kernel

theorem issue490 :
    Active pack490 ⟨0,0,113⟩ ∧
    source pack490 ⟨0,0,113⟩ 452 = 4304491824 ∧
    4304491824 % 2^32 = 9524528 ∧
    address pack490.src 4304491824 ≠ address pack490.src 9524528 ∧
    Active transpose490 ⟨0,134217604,31⟩ ∧
    target transpose490 ⟨0,134217604,31⟩ = 4294967296 ∧
    4294967296 % 2^32 = 0 ∧
    address transpose490.dst 4294967296 ≠ address transpose490.dst 0 := by
  unfold Active
  decide +kernel

theorem issue518 : 4100 % 16 ≠ 0 ∧ ∀ i, address 4100 i % 4 = 0 := by
  constructor
  · decide
  · intro i; unfold address; omega

end Hcu.Layout.Grid
