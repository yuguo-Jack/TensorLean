import Hcu.Check.Feed

namespace Hcu.Contiguous.Dispatch

-- s9=16 column tiles, s10=m row tiles. PCs 186..217 redistribute
-- the last 128-block stripe using its actual height (possibly <8).
def height (m stripe : Nat) := min 8 (m-8*stripe)
def x (m b : Nat) := (b%128) / height m (b/128)
def y (m b : Nat) := 8*(b/128) + b%128 % height m (b/128)
def block (m i j : Nat) := 128*(i/8) + j*height m (i/8) + i%8

-- Arithmetic postcondition of the reciprocal-based quotient and
-- single correction. The premise must hold for each physical use.
def adjust (a d q : Nat) := if a-q*d = d then (q+1,0) else (q,a-q*d)

theorem correct (a d q : Nat) (pos : 0 < d) (lo : q*d ≤ a) (hi : a ≤ q*d+d) :
    adjust a d q = (a/d,a%d) := by
  by_cases h : a-q*d = d
  · have eq : a = (q+1)*d := by rw [Nat.succ_mul]; omega
    rw [adjust,ite_eq_left h,eq,Nat.mul_div_cancel _ pos,Nat.mul_mod_left]
  · have small : a-q*d < d := by omega
    have eq : (a-q*d)+d*q = a := by rw [Nat.mul_comm d]; omega
    have div := Nat.add_mul_div_left (a-q*d) q pos
    have mod := Nat.add_mul_mod_self_left (a-q*d) d q
    rw [eq,Nat.div_eq_of_lt small] at div
    rw [eq,Nat.mod_eq_of_lt small] at mod
    simp [adjust,h,div,mod]

theorem valid {m b : Nat} (hb : b < 16*m) :
    x m b < 16 ∧ y m b < m ∧ block m (y m b) (x m b) = b := by
  let d := height m (b/128)
  have pos : 0 < d := by unfold d height; omega
  have a : b%128 < 16*d := by unfold d height; omega
  have little := Nat.mod_lt (b%128) pos
  have h8 : d ≤ 8 := by unfold d height; omega
  have hm : d ≤ m - 8*(b/128) := by unfold d height; omega
  have yi : y m b / 8 = b/128 := by change (8*(b/128)+b%128%d)/8 = _; omega
  have yj : y m b % 8 = b%128%d := by change (8*(b/128)+b%128%d)%8 = _; omega
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr a,?_,?_⟩
  · change 8*(b/128) + b%128%d < m; omega
  · unfold block
    rw [yi,yj]
    change 128*(b/128) + (b%128/d)*d + b%128%d = _
    have eq := Nat.div_add_mod (b%128) d
    rw [Nat.mul_comm d] at eq
    omega

theorem onto {m i j : Nat} (hi : i < m) (hj : j < 16) :
    block m i j < 16*m ∧ x m (block m i j) = j ∧ y m (block m i j) = i := by
  let d := height m (i/8)
  have pos : 0 < d := by unfold d height; omega
  have h8 : d ≤ 8 := by unfold d height; omega
  have hm : d ≤ m - 8*(i/8) := by unfold d height; omega
  have size : i%8 < d := by unfold d height; omega
  have a : j*d ≤ 15*d := Nat.mul_le_mul_right _ (by omega)
  have b : block m i j = 128*(i/8) + j*d + i%8 := rfl
  have outer : block m i j / 128 = i/8 := by omega
  have inner : block m i j % 128 = i%8 + d*j := by rw [Nat.mul_comm d]; omega
  unfold x y
  rw [outer,inner]
  change _ ∧ (i%8 + d*j)/d = j ∧ 8*(i/8) + (i%8 + d*j)%d = i
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt size,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt size]
  omega

def magic (i : Nat) := i * 0x10000001 / 2^31

theorem magic8 (i : Nat) (hi : i < 2^23) : magic i = i/8 := by
  unfold magic; omega

def numerator (b : Nat) := (b/16 - 8*magic (b/16))*16 + b%16
def divisor (m b : Nat) :=
  let r := m - 8*magic m
  if magic (b/16) ≥ magic m then if r = 0 then 8 else r else 8

theorem decodePair {m b : Nat} (hb : b < 16*m) (bound : m < 2^23) :
    numerator b = b%128 ∧ divisor m b = height m (b/128) ∧
    0 < divisor m b ∧ divisor m b ≤ 8 := by
  unfold numerator divisor height
  rw [magic8 _ (by omega),magic8 _ bound]
  dsimp only
  split <;> try split
  all_goals omega

def select (m b q : Nat) :=
  let p := adjust (numerator b) (divisor m b) q
  (p.1,p.2+8*magic (b/16))

theorem selected {m b q : Nat} (hb : b < 16*m) (bound : m < 2^23)
    (lo : q*divisor m b ≤ numerator b)
    (hi : numerator b ≤ q*divisor m b + divisor m b) :
    select m b q = (x m b,y m b) := by
  obtain ⟨a,d,pos,_⟩ := decodePair hb bound
  simp only [select,correct _ _ _ pos lo hi]
  simp only [d,a,x,y,magic8 (b/16) (by omega)]
  rw [Nat.div_div_eq_div_mul,Nat.add_comm (_%_)]

def addr (base pitch m b t r : Nat) :=
  Interior.location base 0 (x m b) (y m b) pitch t r

def atCell (base pitch i j : Nat) := base+2*(i*pitch+j)

def writer (m i j : Nat) :=
  (block m (i/256) (j/256),Interior.owner (i%256) (j%256),Interior.source (i%256) (j%256))

theorem writes {m i j : Nat} (base pitch : Nat) (hi : i < 256*m) (hj : j < 4096) :
    let (b,t,r) := writer m i j
    b < 16*m ∧ t < 512 ∧ r < 128 ∧ addr base pitch m b t r = atCell base pitch i j := by
  obtain ⟨hb,c,d⟩ := onto (m:=m) (i:=i/256) (j:=j/256) (by omega) (by omega)
  obtain ⟨ht,hr,u,v⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  refine ⟨hb,ht,hr,?_⟩
  simp only [addr,Interior.location,Interior.address,c,d,u,v,Interior.linear,atCell]
  rw [Nat.div_add_mod,Nat.div_add_mod,Nat.zero_add]

theorem raceFree {base pitch m b z t r u v : Nat}
    (stride : 4096 ≤ pitch) (hb : b < 16*m) (hz : z < 16*m)
    (ht : t < 512) (hr : r < 128) (hu : u < 512) (hv : v < 128)
    (l : addr base pitch m b t r < addr base pitch m z u v + 2)
    (h : addr base pitch m z u v < addr base pitch m b t r + 2) :
    b = z ∧ t = u ∧ r = v := by
  obtain ⟨xb,_,bi⟩ := valid hb
  obtain ⟨xz,_,zi⟩ := valid hz
  obtain ⟨a,d,e⟩ := Interior.tileDisjoint (by omega) (by omega) ht hr hu hv l h
  rw [a,d] at bi
  exact ⟨bi.symm.trans zi,e⟩

theorem inside {m b t r : Nat} (base pitch : Nat)
    (stride : 4096 ≤ pitch) (hb : b < 16*m) (ht : t < 512) (hr : r < 128) :
    ∃ i j, i < 256*m ∧ j < 4096 ∧ addr base pitch m b t r = atCell base pitch i j ∧
      addr base pitch m b t r + 2 ≤ base+2*(256*m*pitch) := by
  obtain ⟨xb,yb,_⟩ := valid hb
  obtain ⟨hi,hj,_⟩ := Interior.inverse t r ht hr
  let i := 256*y m b + Interior.idx t r
  let j := 256*x m b + Interior.col t r
  have a : i < 256*m := by unfold i; omega
  have d : j < 4096 := by unfold j; omega
  have step := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt a)
  rw [Nat.succ_mul] at step
  have ad : addr base pitch m b t r = atCell base pitch i j := by
    simp only [addr,Interior.location,Interior.address,Interior.linear,atCell,i,j,Nat.zero_add]
  refine ⟨i,j,a,d,ad,?_⟩
  rw [ad,atCell]
  omega

-- This prefix is fixed to one GEMM, one batch and one split. The
-- external and internal argument table branches are both bound.
open Attention.Raw in
def guards (c : Attention.Raw.Code) : Bool :=
  (c.extract 0 137 == #[
    two 0xc00206c0 0x0, two 0xc0020a80 0x18, two 0xc0060180 0x4, two 0xc0061880 0x1c,
    two 0xc0060000 0xc, 0xbf8cc07f, two 0xbefc00ff 0x10000, 0x7fec0300,
    0xbf128006, 0xbf840005, two 0xbe9a00ff 0x8c, 0x9216841b,
    0xbe900100, 0xbf820004, two 0xbe9a00ff 0x80, 0xbe960080,
    0xbe900106, 0xbe980081, 0xbe970080, two 0xc0080308 0x16,
    0xb41b0001, 0xbf850015, 0xbf8cc07f, 0x8f14880c,
    two 0x86120cff 0xff, 0x82148014, 0x8f15880d, two 0x86120dff 0xff,
    0x82158015, 0x92141514, 0x92140e14, 0x92142a14,
    0x80171417, 0xbf0a1702, 0xbf850013, 0x80161a16,
    two 0xc0080308 0x16, 0x80188118, 0xbf0a1b18, 0xbf85ffeb,
    0xbf8cc07f, 0x8f14880c, two 0x86120cff 0xff, 0x82148014,
    0x8f15880d, two 0x86120dff 0xff, 0x82158015, 0x92141514,
    0x92140e14, 0x92142a14, 0x80171417, 0x808b8118,
    0x80881417, 0x80820802, 0xbf128006, 0xbf84000f,
    0x9780001b, 0x82018001, two 0x920bff0b 0x8c, 0x80000b00,
    0x82018001, two 0xc0120500 0x0, two 0xc00a0900 0x40, two 0xc0060a00 0x50,
    two 0xc00a1700 0x58, 0xbf82000e, two 0x920bff0b 0x80, 0x80060b06,
    0x82078007, two 0xc0120503 0x0, two 0xc00a0903 0x40, two 0xc0020a03 0x50,
    two 0xc0020a43 0x60, two 0xc00a1703 0x70, 0xbf8cc07f, two 0x7e0c02ff 0x100,
    0x7e0a0214, 0x7e080d06, 0x7e084704, 0x7e0e0d05,
    0xa080f04, 0x7e080f04, 0x100e0d04, 0x6a0e0f05,
    two 0xd0cd006a 0x10107, two 0xd11c6a04 0x1a90104, two 0x7e0c02ff 0x100, 0x7e0a0215,
    0x7e120504, 0x7e080d06, 0x7e084704, 0x7e0e0d05,
    0xa080f04, 0x7e080f04, 0x100e0d04, 0x6a0e0f05,
    two 0xd0cd006a 0x10107, two 0xd11c6a04 0x1a90104, 0x7e140504, 0xbf068015,
    0xbf840001, 0xbf810000, 0x92380a09, 0x92382a38,
    0x7e080c38, 0x7e084704, 0x7e0a0c02, 0xa080b04,
    0x7e080f04, two 0xd1080005 0x7104, 0x6a0a0a02, two 0xd0da007e 0x7105,
    0x68080881, 0xbefe01c1, 0x7e700504, 0xbe840038,
    0x9238090a, 0x92380438, 0x92382a38, 0x80823802,
    0x7e080c09, 0x7e084704, 0x7e0a0c02, 0xa080b04,
    0x7e080f04, two 0xd1080005 0x1304, 0x6a0a0a02, two 0xd0da007e 0x1305,
    0x68080881, 0xbefe01c1, 0x7e700504, 0xbe830038,
    0x92380903, 0x80823802, 0xbf091604, 0xbf840001,
    0xbf810000]) &&
  (c.extract 186 231 == #[
    two 0xbebc00ff 0x10000001, 0x96393c03, 0x92383c03, 0x8fb89f38,
    0x92398838, 0x80b93903, 0x92390939, 0x80390239,
    0x963b3c0a, 0x923a3c0a, 0x8fba9f3a, 0x923b3a88,
    0x80bc3b0a, 0xbf06803c, 0xbebc0288, 0xbf093a38,
    0x853a883c, 0x7e080c3a, 0x7e084704, 0x7e0a0c39,
    0xa080b04, 0x7e080f04, two 0xd1080005 0x7504, 0x6a0a0a39,
    two 0xd0da007e 0x7505, 0x68080881, 0x7e0a0280, 0xbefe01c1,
    0x7e040504, 0x7e060505, 0x92388838, 0x80033803,
    two 0x960d03ff 0x100, two 0x920c03ff 0x100, 0x8e8c820c, 0x802c0c62,
    0x822d0d63, 0x8e2e8215, 0x81ae0c2e, two 0xbeaf00ff 0x20000,
    0x7e140280, two 0xe0501000 0x800bfa0a, 0xbf8c0f70, 0xbf8a0000,
    0x7ec005fa])

def Owner (m base pitch i j b t r : Nat) :=
  b < 16*m ∧ t < 512 ∧ r < 128 ∧ addr base pitch m b t r = atCell base pitch i j

def Covers (c : Attention.Raw.Code) (m n base pitch : Nat) :=
  (∀ i j, i < 256*m → j < 4096 →
    let (b,t,r) := writer m i j
    Owner m base pitch i j b t r ∧
    (∀ u, u < 64*n → Feed.Routed c n t r u) ∧
    (∀ d, Feed.result d n t r = Feed.spec d n (i%256) (j%256)) ∧
    ∀ z l s, Owner m base pitch i j z l s → (z,l,s) = (b,t,r)) ∧
  (∀ b t r, b < 16*m → t < 512 → r < 128 →
    ∃ i j, i < 256*m ∧ j < 4096 ∧ addr base pitch m b t r = atCell base pitch i j ∧
      addr base pitch m b t r + 2 ≤ base+2*(256*m*pitch)) ∧
  (∀ b z t r u v, b < 16*m → z < 16*m → t < 512 → r < 128 → u < 512 → v < 128 →
    addr base pitch m b t r < addr base pitch m z u v + 2 →
    addr base pitch m z u v < addr base pitch m b t r + 2 →
    b = z ∧ t = u ∧ r = v)

theorem covers {c n m base pitch} (ok : Feed.Tile c n) (stride : 4096 ≤ pitch) :
    Covers c m n base pitch := by
  refine ⟨?_,fun _ _ _ => inside base pitch stride,fun _ _ _ _ _ _ => raceFree stride⟩
  intro i j hi hj
  have h := writes base pitch hi hj
  have core := ok.2.2.2.2.2 (i%256) (j%256) (by omega) (by omega)
  dsimp only [writer] at h ⊢
  obtain ⟨hb,ht,hr,a⟩ := h
  refine ⟨⟨hb,ht,hr,a⟩,core.1,core.2.2,?_⟩
  rintro z l s ⟨hz,hl,hs,eq⟩
  obtain ⟨e,f,g⟩ := raceFree stride hz hb hl hs ht hr (by rw [eq,a]; omega) (by rw [eq,a]; omega)
  exact Prod.ext e (Prod.ext f g)

def Grid (c : Attention.Raw.Code) (n : Nat) :=
  guards c = true ∧ Feed.Tile c n ∧
  ∀ m, m < 2^23 →
    (∀ b q, b < 16*m → q*divisor m b ≤ numerator b →
      numerator b ≤ q*divisor m b + divisor m b → select m b q = (x m b,y m b)) ∧
    ∀ base pitch, 4096 ≤ pitch → Covers c m n base pitch

theorem grid {c n} (code : guards c = true) (ok : Feed.Tile c n) : Grid c n :=
  ⟨code,ok,fun _ bound => ⟨fun _ _ hb => selected hb bound,fun _ _ => covers ok⟩⟩

#print axioms grid
end Hcu.Contiguous.Dispatch
