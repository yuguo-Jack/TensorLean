import Hcu.Check.ALU
import Hcu.Check.Interior
import Hcu.Reconstruct.Masked

namespace Hcu.Contiguous.Feed
open Hcu.Attention.Raw

-- T is a consumer thread, R an accumulator register, U a physical
-- halfword in the sequence of MMACs for this accumulator.
def logical (u : Nat) := Masked.logicalK u

def rawDS (l : Nat) :=
  16*(l/16) + 1024*(l%4) + 128*(l%16/4) + 32*(l%4)

-- PCs 165-183 produce v244 and v249 from the exceptional lanes.
def fixup (l halfPage : Nat) : Bool :=
  if halfPage == 0 then l == 47 || l == 63
  else l == 45 || l == 61 || l%16 == 15 || l%16 == 14

def ds (l a h : Nat) :=
  let correction := if a%2 == 1 && fixup l h then 1024 else 0
  rawDS l - correction + (a/2*4096 + a%2*512 + h*64)

-- One 16-byte direct-to-LDS packet. The two high bits of M0 are
-- interpreted as a cyclic 32-byte shift inside the 1 KiB wave.
def packet (w p l : Nat) := 4096*p + 1024*w + (16*l + 32*w)%1024

def origin (l a h : Nat) := 8*(l%16/4+4*(a%2)) + l/16 + 4*h

theorem matchDS (l a h : Nat) (hl : l < 64) (ha : a < 16) (hh : h < 2) :
    l%4 < 4 ∧ a/2 < 8 ∧ origin l a h < 64 ∧
    ds l a h = packet (l%4) (a/2) (origin l a h) := by
  have tiny : ∀ l : Fin 64, ∀ a h : Fin 2,
      ds l a h = packet (l.val%4) 0 (origin l a h) := by decide +kernel
  have eq := tiny ⟨l,hl⟩ ⟨a%2,by omega⟩ ⟨h,hh⟩
  change ds l (a%2) h = packet (l%4) 0 (origin l (a%2) h) at eq
  simp only [ds,origin,packet,Nat.mod_mod,Nat.div_eq_of_lt (Nat.mod_lt a (by decide : 0 < 2))] at eq ⊢
  omega

theorem disjoint (w p l x q m : Nat)
    (hw : w < 4) (hx : x < 4) (hl : l < 64) (hm : m < 64)
    (eq : packet w p l + 16 > packet x q m) (eq' : packet x q m + 16 > packet w p l) :
    w = x ∧ p = q ∧ l = m := by
  unfold packet at *
  have : p = q := by omega
  have : w = x := by omega
  subst x
  omega

def la (t u : Nat) := t%16 + 16*(u%16/4)
def lb (t r u : Nat) := t%64/16 + 4*(r%4) + 16*(u%16/4)
def aSlot (r : Nat) := r%64/4
def bSlot (r u : Nat) := r/64*2 + u%64/32

-- A offsets are computed at PCs 231-290 by producers w+8.
def aRow (w p l : Nat) := w + 4*(l/8) + 32*p
def aK (l u : Nat) := 64*(u/64) + 8*(l%8) + 4*(u%32/16) + u%4
-- B is loaded with idxen offen. The stride is split between the
-- descriptor and the residual vector offset in PCs 291-347.
def bRow (w s l : Nat) := l%16 + 32*w + 16*(s/2)
def bK (s l u : Nat) := 64*(u/64) + 8*(l/16) + 32*(s%2) + 4*(u%32/16) + u%4

def operands (t r u : Nat) :=
  let l := la t u
  let q := origin l (aSlot r) (u%64/32)
  let b := lb t r u
  let s := bSlot r u
  (aRow (l%4) (aSlot r/2) q, aK q u, bRow (t/64) s b, bK s b u)

theorem coords (t r u : Nat) :
    operands t r u = (Interior.col t r, logical u, Interior.idx t r, logical u) := by
  simp only [operands,aRow,aK,bRow,bK,origin,la,lb,aSlot,bSlot,
    Interior.idx,Interior.col,logical,Masked.logicalK,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

def inverse (k : Nat) := 32*(k/32) + 16*(k%8/4) + 4*(k%32/8) + k%4

theorem shift (k n : Nat) :
    logical (k + 32*n) = logical k + 32*n ∧
    inverse (k + 32*n) = inverse k + 32*n := by
  have a : (k + 32*n)%32 = k%32 := by omega
  have b : (k + 32*n)%16 = k%16 := by omega
  have c : (k + 32*n)%8 = k%8 := by omega
  have d : (k + 32*n)%4 = k%4 := by omega
  unfold inverse logical Masked.logicalK
  rw [a,b,c,d]
  omega

theorem inv (k : Nat) : inverse (logical k) = k ∧ logical (inverse k) = k := by
  have all : ∀ k : Fin 32, inverse (logical k) = k.val ∧ logical (inverse k) = k.val := by
    decide +kernel
  have small := all ⟨k%32,by omega⟩
  change inverse (logical (k%32)) = k%32 ∧ logical (inverse (k%32)) = k%32 at small
  have aux (m n : Nat) (h : inverse (logical m) = m ∧ logical (inverse m) = m) :
      inverse (logical (m+32*n)) = m+32*n ∧ logical (inverse (m+32*n)) = m+32*n := by
    rw [(shift m n).1,(shift m n).2,(shift _ n).2,(shift _ n).1,h.1,h.2]
    exact ⟨rfl,rfl⟩
  simpa only [Nat.mod_add_div] using aux (k%32) (k/32) small

theorem order (n : Nat) : ((List.range (64*n)).map logical).Perm (List.range (64*n)) := by
  have left (u : Nat) : inverse (logical u) = u := (inv u).1
  have unique : ((List.range (64*n)).map logical).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {a b} _ _ h eq =>
      h (by rw [← left a,← left b,eq])) List.nodup_range
  apply (List.perm_ext_iff_of_nodup unique List.nodup_range).mpr
  intro k
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨u,hu,rfl⟩
    unfold logical Masked.logicalK
    omega
  · intro h
    refine ⟨inverse k,?_,?_⟩
    · unfold inverse; omega
    · exact (inv k).2

def aOffset (ld w p l : Nat) :=
  16 + 16*(l%8) + (2*ld)*aRow w p l
def bOffset (ld stride w s l : Nat) :=
  let index := (2*ld / stride)*bRow w s l
  let offset := (2*ld % stride)*bRow w s l + 16*(l/16) + 64*(s%2) + 16
  stride * index + offset

theorem boff (ld stride w s l : Nat) :
    bOffset ld stride w s l = 16 + 16*(l/16) + 64*(s%2) + (2*ld)*bRow w s l := by
  have h := congrArg (· * bRow w s l) (Nat.div_add_mod (2*ld) stride)
  rw [Nat.add_mul,Nat.mul_assoc] at h
  simp only [bOffset]
  omega

-- S28:29 and S30:31 have been biased by -16. Descriptor steps
-- consume 128 bytes per visit for split=1. Both sources must use the
-- same logical K index for the register pair that reaches the store.
def packetAddr (base offset u : Nat) :=
  base - 16 + 128*(u/64) + offset + (8*(u%32/16) + 2*(u%4))
def addresses (ba bb lda ldb stride t r u : Nat) :=
  let l := la t u
  let q := origin l (aSlot r) (u%64/32)
  (packetAddr ba (aOffset lda (l%4) (aSlot r/2) q) u,
   packetAddr bb (bOffset ldb stride (t/64) (bSlot r u) (lb t r u)) u)

theorem inputs (ba bb lda ldb stride t r u : Nat) (ha : 16 ≤ ba) (hb : 16 ≤ bb) :
    addresses ba bb lda ldb stride t r u =
      (ba + 2*(lda*Interior.col t r + logical u),
       bb + 2*(ldb*Interior.idx t r + logical u)) := by
  have h := coords t r u
  simp only [operands,Prod.mk.injEq] at h
  obtain ⟨a,k,b,m⟩ := h
  simp only [addresses,packetAddr,boff,aOffset,a,b,Nat.mul_add,← Nat.mul_assoc]
  unfold aK at k
  unfold bK at m
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

-- Exact integer reference. Floating point order remains the physical
-- list, and the two products in the epilogue may round independently.
structure Data where
  a : Nat → Nat → Int
  b : Nat → Nat → Int
  sa : Nat → Int
  sb : Nat → Int
  group : Nat → Nat

def product (d : Data) (t r u : Nat) :=
  let (a,k,b,l) := operands t r u
  d.a a k * d.b b l

def scale (d : Data) (t r : Nat) :=
  let a := t%16 + 16*(r%64/4)
  let b := t%64/16 + 32*(t/64) + 4*(4*(r/64)+r%4)
  d.sa a * (if d.group b = 0xffffffff then 0 else d.sb b)

def result (d : Data) (n t r : Nat) :=
  scale d t r * ((List.range (64*n)).map (product d t r)).sum

def spec (d : Data) (n i j : Nat) :=
  d.sa j * (if d.group i = 0xffffffff then 0 else d.sb i) *
    ((List.range (64*n)).map fun k => d.a j k * d.b i k).sum

private theorem permSum {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem dot (d : Data) (n t r : Nat) :
    result d n t r = spec d n (Interior.idx t r) (Interior.col t r) := by
  have hs : t%64/16 + 32*(t/64) + 4*(4*(r/64)+r%4) = Interior.idx t r := by
    unfold Interior.idx; omega
  unfold result scale spec
  rw [hs]
  congr 1
  simp only [show product d t r = (fun u => d.a (Interior.col t r) (logical u) * d.b (Interior.idx t r) (logical u)) by funext u; simp only [product,coords]]
  have eq := permSum ((order n).map (fun k => d.a (Interior.col t r) k * d.b (Interior.idx t r) k))
  rw [List.map_map] at eq
  exact eq

-- Two wave cohorts, two alternating 32 KiB pages, two halves of
-- each panel. The second read is interrupted by the next B prefetch.
def dsPC (cohort page h a : Nat) :=
  702 + 363*cohort + 181*page + 84*h + a + (if h = 1 ∧ a ≥ 8 then 4 else 0)

def dsWord (page h a : Nat) :=
  let v := if a%2 = 0 then 242 else if h = 0 then 244 else 249
  two (0xd9fe0000 + page*32768 + a/2*4096 + a%2*512 + h*64)
      (16777216*(128+4*a)+v)

def macPC (cohort page h j : Nat) :=
  719 + 364*cohort + 181*page + 93*h + j + (if j = 0 then 0 else 1)

def bWord (page s : Nat) :=
  two 0xe05c3000 (0x800cc0e8 + 4096*page + 1026*s)

def pk (d a b : Nat) := two (0xd3954000 + d) (256+a + 512*(256+b))

def epilogue (c : Code) (i : Nat) : Bool :=
  let j := i%8
  let pc := 1571+16*(i/8)+j
  let dst := 180+2*j
  let a := 136+2*(i%32/2)
  let b := 168+4*(i/32)+2*(j%2)
  c[pc]? == some (pk dst a b) &&
  c[pc+8]? == some (pk (2*i) dst (2*i))

def masks (c : Code) (j : Nat) :=
  c[1521+j]? == some (two (0xd86c0000 + 16*j) (0xa80000fc + 16777216*j)) &&
  c[1529+j]? == some (two (0xd86c0000 + 16*j) (0xb00000fe + 16777216*j)) &&
  c[1539+2*j]? == some (two 0xd0ca0032 (0x183b0+j)) &&
  c[1540+2*j]? == some (two (0xd10000a8+j) (0xc901a8+j))

def scales (c : Code) (j : Nat) :=
  c[1505+j]? == some (two (0xd86c0000 + 64*j) (0x880000fd + 33554432*j)) &&
  c[1555+j]? == some (0x7f120388 + 262146*j)

-- Compare the instruction words at each operand producer and user,
-- including both possible even-page B producers.
def fetches (c : Code) (cohort page r v : Nat) :=
  let h := v/2
  let a := aSlot r
  let b := bSlot r (16*v)
  let j := r/4+32*(v%2)
  let srcA := 128+4*a+2*(v%2)
  let srcB := 192+16*page+4*b+2*(v%2)
  let dst := 4*(r/4)
  let prefetch := 794 + 363*cohort + 181*(1-page)
  c[dsPC cohort page h a]? == some (dsWord page h a) &&
  c[prefetch+b]? == some (bWord page b) &&
  (page != 0 || c[685+b]? == some (bWord page b)) &&
  c[macPC cohort page h j]? == some (two (0xffd40000+dst) (triplet srcA srcB dst)) &&
  epilogue c (r/2)

-- Compare the executed symbolic ALU outputs against the producer,
-- consumer and scale formulas used by the address and dot proofs.
def aExpr (w p l : Nat) := ALU.Expr.mk (16+16*(l%8)) (aRow w p l) 0 0
def bIndex (w s l : Nat) := ALU.Expr.mk 0 0 (bRow w s l) 0
def bOff (w s l : Nat) := ALU.Expr.mk (16+16*(l/16)+64*(s%2)) 0 0 (bRow w s l)

def dsReg (l h : Nat) := rawDS l - if fixup l h then 1024 else 0

def same (f : ALU.File) (r : Nat) (v : ALU.Expr) :=
  decide (f[256+r]! = some v)

def projection (c : Code) (t : Nat) :=
  let l := t%64
  let w := t/64
  (ALU.lane c t).any fun f =>
    if t ≥ 512 then
      same f 240 (ALU.val (16*(t%256))) &&
      (List.range 8).all fun p => same f (224+p) (aExpr (w%4) p l)
    else
      same f 242 (ALU.val (rawDS l)) &&
      same f 244 (ALU.val (dsReg l 0)) && same f 249 (ALU.val (dsReg l 1)) &&
      ((List.range 4).all fun s =>
        same f (232+2*s) (bIndex w s l) && same f (233+2*s) (bOff w s l)) &&
      (ALU.tail c t).any fun v =>
        same v 250 (ALU.val (4*(t%256))) && same v 251 (ALU.val (4*(t%256))) &&
        same v 253 (ALU.val (4*(t%16))) &&
        same v 252 (ALU.val (4096+4*(l/16+32*w))) &&
        same v 254 (ALU.val (8192+4*(l/16+32*w)))

def emitted (c : Code) := (List.range 768).all (projection c)

def Aligned (c : Code) :=
  (∀ t, t < 768 → projection c t = true) ∧
  (∀ w p l, w < 4 → p < 8 → l < 64 →
    ∃ f, ALU.lane c (512+64*w+l) = some f ∧
      f[256+240]! = some (ALU.val (1024*w+16*l)) ∧
      ∀ ld, (f[256+(224+p)]!).map (fun e => e.eval (2*ld) 0 0) = some (aOffset ld w p l)) ∧
  (∀ w s l, w < 8 → s < 4 → l < 64 →
    ∃ f, ALU.lane c (64*w+l) = some f ∧
      f[256+242]! = some (ALU.val (rawDS l)) ∧
      f[256+244]! = some (ALU.val (dsReg l 0)) ∧
      f[256+249]! = some (ALU.val (dsReg l 1)) ∧
      ∀ ld stride, (do
        let a ← f[256+(232+2*s)]!
        let b ← f[256+(233+2*s)]!
        return stride*a.eval 0 (2*ld/stride) (2*ld%stride) +
          b.eval 0 (2*ld/stride) (2*ld%stride)) = some (bOffset ld stride w s l))

theorem aligned {c} (ok : emitted c = true) : Aligned c := by
  simp only [emitted,List.all_eq_true,List.mem_range] at ok
  refine ⟨ok,?_,?_⟩
  · intro w p l hw hp hl
    have h := ok (512+64*w+l) (by omega)
    have a : (512+64*w+l)/64%4 = w := by omega
    have b : (512+64*w+l)%64 = l := by omega
    have d : 16*((512+64*w+l)%256) = 1024*w+16*l := by omega
    simp only [projection,ite_eq_left (by omega : 512+64*w+l ≥ 512),Option.any_eq_true,
      Bool.and_eq_true,List.all_eq_true,List.mem_range,same,decide_eq_true_eq,a,b,d] at h
    obtain ⟨f,run,m0,vec⟩ := h
    refine ⟨f,run,m0,?_⟩
    intro ld
    rw [vec p hp]
    simp only [aExpr,ALU.Expr.eval,Option.map_some,aOffset,Nat.zero_mul,Nat.add_zero]
    rw [Nat.mul_comm (aRow _ _ _)]
  · intro w s l hw hs hl
    have h := ok (64*w+l) (by omega)
    have a : (64*w+l)/64 = w := by omega
    have b : (64*w+l)%64 = l := by omega
    simp only [projection,ite_eq_right (by omega : ¬(64*w+l ≥ 512)),Option.any_eq_true,
      Bool.and_eq_true,List.all_eq_true,List.mem_range,same,decide_eq_true_eq,a,b] at h
    obtain ⟨f,run,⟨⟨⟨d0,d1⟩,d2⟩,vec⟩,_⟩ := h
    refine ⟨f,run,d0,d1,d2,?_⟩
    intro ld stride
    rw [(vec s hs).1,(vec s hs).2]
    simp [ALU.Expr.eval,bIndex,bOff,bOffset]
    rw [Nat.mul_comm (bRow _ _ _) (2*ld/stride), Nat.mul_comm (bRow _ _ _) (2*ld%stride)]
    omega

-- Fixed instruction slices for lane arithmetic, stride selection, M0,
-- descriptor updates and scale gathers. The interpretation of these
-- straight-line blocks is part of the projection, not a full ISA decoder.
def headers (c : Code) :=
  c[144]? == some 0x2101ec86 && c[145]? == some 0x7e920580 &&
  (c.extract 469 474 == #[0x7e7805f0,0x86464983,0x8e469146,0x873c463c,0xbed0003c]) &&
  (c.extract 137 141 == #[
    0x809c901c, 0x829d801d, 0x809e901e, 0x829f801f]) &&
  (c.extract 146 147 == #[
    two 0xbec800ff 0x10000]) &&
  (c.extract 291 312 == #[
    0xbecc0080, two 0xbf09ff26 0x80, 0xbecc0288, two 0xbf09ff26 0x100,
    0xbecc0289, two 0xbf09ff26 0x200, 0xbecc028a, two 0xbf09ff26 0x400,
    0xbecc028b, two 0xbf09ff26 0x800, 0xbecc028c, 0x8e4a4c81,
    0x8e448126, 0xbf0a4a44, 0xbf850004, 0x8f4e4c44,
    0x8e4f4c4e, 0x80cf4f44, 0xbf820002, 0xbece0081,
    0xbecf0080]) &&
  (c.extract 459 463 == #[
    two 0x9236ff2a 0x80, 0xbee50036, two 0x9236ff2a 0x80, 0xbee40036]) &&
  (c.extract 481 497 == #[
    0xbefc003c, two 0xe05d1000 0x800b00e0, two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e1,
    two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e2, two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e3,
    two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e4, two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e5,
    two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e6, two 0x807cff7c 0x1000, two 0xe05d1000 0x800b00e7]) &&
  (c.extract 499 509 == #[
    0x802c652c, 0x822d802d, 0x80b86538, 0x82b98039,
    0xbf068039, 0xbeae0238, two 0x803c3cff 0x8000, two 0x865aff3c 0x1ffff,
    0xbf09485a, 0xbebc0250]) &&
  (c.extract 692 697 == #[
    0x80306430, 0x82318031, 0xbf058105, 0xbeb20280,
    0xbee40280]) &&
  (c.extract 806 811 == #[
    0x80306430, 0x82318031, 0xbf058205, 0xbeb20280,
    0xbee40280]) &&
  (c.extract 987 992 == #[
    0x80306430, 0x82318031, 0xbf058205, 0xbeb20280,
    0xbee40280]) &&
  (c.extract 1169 1174 == #[
    0x80306430, 0x82318031, 0xbf058205, 0xbeb20280,
    0xbee40280]) &&
  (c.extract 1350 1355 == #[
    0x80306430, 0x82318031, 0xbf058205, 0xbeb20280,
    0xbee40280]) &&
  (c.extract 1452 1482 == #[
    0x7e7805fc, 0x96416014, 0x92406014, 0x8ec08240,
    two 0x964302ff 0x400, two 0x924202ff 0x400, 0x80404240, 0x82414341,
    0x802c405c, 0x822d415d, 0x8e2e8214, 0x80ae422e,
    two 0xbeaf00ff 0x20000, 0x96410415, 0x92400415, 0x8ec08240,
    two 0x964303ff 0x400, two 0x924203ff 0x400, 0x80404240, 0x82414341,
    0x8030405e, 0x8231415f, 0x8e328215, 0x80b24232,
    two 0xbeb300ff 0x20000, 0x80344062, 0x82354163, 0x8e368215,
    0x80b64236, two 0xbeb700ff 0x20000]) &&
  (c.extract 1495 1505 == #[
    0xbf8cc07f, 0xbf8a0000, 0xbefc003c, two 0xe0511000 0x800b00fa,
    two 0x807cff7c 0x1000, two 0xe0511000 0x800c00fb, two 0x807cff7c 0x1000, two 0xe0511000 0x800d00fb,
    0xbf8c0f70, 0xbf8a0000]) &&
  (c.extract 1537 1539 == #[
    0xbf8cc07f, 0xbf8a0000])

def check (c : Code) := emitted c && headers c &&
  (List.range 8).all (masks c) && (List.range 16).all (scales c) &&
  (List.range 2).all fun cohort => (List.range 2).all fun page =>
    (List.range 128).all fun r => (List.range 4).all (fetches c cohort page r)

-- Each use is between release of its own generation and reuse of its
-- page. Ordinals count already passed barriers, including 689 and 691.
def epoch (g halfPage : Nat) := 2*g+2+halfPage

theorem ready (n g h : Nat) (hg : g < n) (hh : h < 2) :
    2*g+2 ≤ epoch g h ∧ epoch g h < 2*(g+2) ∧ epoch g h ≤ 2*n+1 := by
  unfold epoch; omega

def Routed (c : Code) (n t r u : Nat) :=
  let l := la t u
  let a := aSlot r
  let h := u%64/32
  let g := u/64
  let q := origin l a h
  fetches c (t/256) (g%2) r (u%64/16) = true ∧
  l < 64 ∧ lb t r u < 64 ∧ q < 64 ∧ a/2 < 8 ∧ bSlot r u < 4 ∧
  ds l a h = packet (l%4) (a/2) q ∧
  2*g+2 ≤ epoch g h ∧ epoch g h < 2*(g+2) ∧ epoch g h ≤ 2*n+1 ∧
  operands t r u = (Interior.col t r, logical u, Interior.idx t r, logical u) ∧
  ∀ ba bb lda ldb stride, 16 ≤ ba → 16 ≤ bb →
    addresses ba bb lda ldb stride t r u =
      (ba+2*(lda*Interior.col t r+logical u),bb+2*(ldb*Interior.idx t r+logical u))

def Tile (c : Code) (n : Nat) :=
  Checked c n ∧ Interior.Stores c ∧ Aligned c ∧ check c = true ∧
  ((List.range (64*n)).map logical).Perm (List.range (64*n)) ∧
  ∀ i j, i < 256 → j < 256 →
    let t := Interior.owner i j
    let r := Interior.source i j
    (∀ u, u < 64*n → Routed c n t r u) ∧
    (∀ base group x y ld, Interior.location base group x y ld t r =
      Interior.linear base group x y ld i j) ∧
    (∀ d, result d n t r = spec d n i j)

theorem refineTile {c n} (ok : check c = true) (play : Checked c n)
    (out : Interior.Stores c) : Tile c n := by
  refine ⟨play,out,?_,ok,order n,?_⟩
  · simp only [check,Bool.and_eq_true] at ok
    exact aligned ok.1.1.1.1
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  intro i j hi hj t r
  obtain ⟨ht,hr,a,b⟩ := Interior.onto i j hi hj
  change t < 512 at ht
  change r < 128 at hr
  change Interior.idx t r = i at a
  change Interior.col t r = j at b
  refine ⟨?_,fun base group x y ld => ?_,fun d => ?_⟩
  · intro u hu
    have hl : la t u < 64 := by unfold la; omega
    have hh : u%64/32 < 2 := by omega
    obtain ⟨_,hp,hq,eq⟩ := matchDS (la t u) (aSlot r) (u%64/32) hl (by unfold aSlot; omega) hh
    obtain ⟨lo,reuse,last⟩ := ready n (u/64) (u%64/32) (by omega) hh
    exact ⟨ok.2 _ (by omega) _ (by omega) _ hr _ (by omega),hl,
      by unfold lb; omega,hq,hp,by unfold bSlot; omega,eq,lo,reuse,last,
      coords t r u,fun ba bb lda ldb stride => inputs ba bb lda ldb stride t r u⟩
  · unfold Interior.location
    rw [Interior.address,a,b]
  · rw [dot,a,b]

#print axioms refineTile
end Hcu.Contiguous.Feed
