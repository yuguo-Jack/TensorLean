import Hcu.Check.Flow
import Hcu.Check.Axis
import Hcu.Gfx.Decode

namespace Hcu.Attention.Raw

-- Each row is w, or w+(y+1)*2^32. The DTK row split is an explicit
-- input. A one-word literal may not stand in for a two-word operation.
abbrev radix : Nat := 4294967296
abbrev Code := Array Nat

def two (w y : Nat) := w+(y+1)*radix
def fst (code : Code) (i : Nat) := code[i]?.getD 0 % radix
def snd (code : Code) (i : Nat) := code[i]?.getD 0 / radix - 1
def branch (w : Nat) := [0xbf82,0xbf84,0xbf85,0xbf86,0xbf87,0xbf88,0xbf89].contains (w/65536)
def matrix (w : Nat) := w/256 == 0xffd400 || w/256 == 0xffd000

def boundaries (code : Code) : Bool := Id.run do
  let mut starts := 0
  let mut offset := 0
  let mut jumps : List Nat := []
  for row in code do
    if row ≥ two 0 radix then return false
    starts := starts ||| (1 <<< offset)
    if branch (row%radix) then
      if row ≥ radix then return false
      let some next := Gfx.target offset (row%65536) | return false
      jumps := next :: jumps
    offset := offset + (if row < radix then 1 else 2)
  return jumps.all fun j => starts.testBit j

def triplet (a b c : Nat) := (256+a) + 512*(256+b) + 262144*(256+c)

def checkStep (code : Code) (bf trans : Bool) (s : Step) : Bool := Id.run do
  let tag := if bf then 0xffd40000 else 0xffd00000
  if code[s.pc]? != some (two (tag+s.dst) (triplet s.a s.b s.c)) then return false
  if fst code s.readPC / 65536 != (if trans then 0xd9f0 else 0xd9fe) ||
    snd code s.readPC / 16777216 != s.readReg then return false
  let wait := fst code s.waitPC
  if wait / 65536 != 0xbf8c || wait/256%16 != s.limit then return false
  let mut count := 0
  for k in [s.readPC+1:s.waitPC] do
    let w := fst code k
    if branch w then return false
    if (w/65536 == 0xd9f0 || w/65536 == 0xd9fe || w/65536 == 0xd87e) then
      count := count+1
  return count == s.newer

def packWord (bf : Bool) (dst lo hi : Nat) :=
  two ((if bf then 0xd2130000 else 0xd2960000)+dst) (256+lo + 512*(256+hi))

def binary (op dst x y : Nat) := op+131072*dst+512*y+256+x

def checkFlow (code : Code) (bf : Bool) (s : Flow) : Bool :=
  let fma := [0,1].any fun i =>
    i ≤ s.z && i ≤ s.score && i ≤ s.gain && i ≤ s.bias &&
    code[s.affine]? == some (two (0xd3934000+(s.z-i))
      (0x18000000 + triplet (s.score-i) (s.gain-i) (s.bias-i)))
  let ex := 0x7e004100 + s.p*131072+s.arg
  let p := snd code s.pack
  let lo := p%512-256
  let hi := p/512-256
  fma && code[s.exponential]? == some ex &&
    lo < 256 && hi < 256 && code[s.pack]? == some (packWord bf s.dst lo hi) &&
    s.src == (if s.half == 0 then lo else hi) &&
    (s.mul == 0 ||
      (code[s.sub]? == some (binary 0x04000000 s.diff s.dp s.delta) &&
       code[s.mul]? == some (binary 0x0a000000 s.gradient s.left s.right)))

def allSites (code : Code) (qs : List Chain) : Bool := Id.run do
  let mut mask := 0
  for q in qs do
    for s in q.steps do
      mask := mask ||| (1 <<< s.pc)
  for i in [:code.size] do
    if mask.testBit i != matrix (fst code i) then return false
  return true

-- Recompute the input stripe and offsets from the actual words. Equal
-- address register numbers do not imply equal contents across updates.
def stripe (code : Code) (q : Chain) : Bool := Id.run do
  let some first := q.steps.head? | return false
  let b0 := fst code first.readPC % 65536
  let stride := (fst code ((q.steps[1]?.getD first).readPC)) % 65536 - b0
  if q.transposed && stride != 2048 && stride != 4096 then return false
  let mut part := 0
  for s in q.steps do
    if snd code s.readPC % 16777216 != snd code first.readPC % 16777216 then return false
    let delta := fst code s.readPC % 65536
    if !q.transposed then
      if s.lo != s.hi || fst code s.lo != 0xdc5c8000 + 64*(part/2) ||
          snd code s.lo % 16777216 != snd code first.lo % 16777216 ||
          s.a != snd code s.lo / 16777216 + 2*(part%2) ||
          delta != b0 + 4096*(part/2) then return false
    else if delta != b0 + stride*part then return false
    part := part+1
  return true

-- The gfx938 mask-scale experiment found lane-dependent results for an
-- e32 MUL immediately feeding EXP. Exclude precisely this pair of words,
-- without inferring the latency of other instructions or encodings.
def adjacent (mul ex : Nat) : Bool :=
  mul / 2^25 == 5 && ex / 2^25 == 63 && ex / 512 % 256 == 32 &&
  ex % 512 == 256 + mul / 2^17 % 256

def separated (code : Code) : Bool :=
  (List.range code.size).all fun i => !adjacent (fst code i) (fst code (i+1))

def bound (code : Code) (bf : Bool) (qs : List Chain) (fs : List Flow) : Bool :=
  separated code && boundaries code && allSites code qs &&
  qs.all valid && supplied fs qs &&
  (qs.all fun q => stripe code q && q.steps.all (checkStep code bf q.transposed)) && fs.all (checkFlow code bf)

def Checked (code : Code) (bf : Bool) (qs : List Chain) (fs : List Flow) : Prop :=
  (∀ i, i < code.size → adjacent (fst code i) (fst code (i+1)) = false) ∧
  boundaries code = true ∧ allSites code qs = true ∧
  (∀ q ∈ qs, Contracts q ∧ stripe code q = true ∧
    (Axis.axes q.transposed q.depth).Perm (List.range (16*q.depth)) ∧ ∀ s ∈ q.steps, checkStep code bf q.transposed s = true) ∧
  Connected fs qs ∧ ∀ f ∈ fs, checkFlow code bf f = true

theorem certify {code bf qs fs} (ok : bound code bf qs fs = true) : Checked code bf qs fs := by
  simp only [bound,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨sep,b⟩,sites⟩,val⟩,links⟩,steps⟩,flows⟩ := ok
  simp only [separated,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at sep
  refine ⟨sep,b,sites,?_,connect links,List.all_eq_true.mp flows⟩
  intro q mem
  have checked := List.all_eq_true.mp val q mem
  have route : q.depth = 4 ∨ q.depth = 8 ∧ q.transposed = false := by
    cases ht : q.transposed <;> simp [valid,ht] at checked <;> grind
  obtain ⟨stride,ops⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps q mem)
  exact ⟨certified val q mem,stride,Axis.sweep _ _ route,List.all_eq_true.mp ops⟩

end Hcu.Attention.Raw
