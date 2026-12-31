import Std
/-!
Dense BF16 operand provenance. The boundary is a read event, including
its encoded address operands, displacement and dynamic visit. A read
does not by itself certify the contents or readiness of that memory.
The dots and packed fragments below are *derived*, never assigned by PC.
-/
namespace Hcu.Attention.Operands

structure Cell where
  visit : Nat
  half : Nat
  stripe : Nat
  slot : Nat
  deriving DecidableEq, Repr

inductive Value
  | lost
  | left (dp : Bool) (half part word : Nat)
  | right (dp : Bool) (visit stripe part word : Nat)
  | trans (grad : Bool) (visit stripe part word : Nat)
  | dot (dp : Bool) (cell : Cell) (depth : Nat)
  | lse (row : Nat)
  | neg (row : Nat)
  | bias (row : Nat)
  | delta (row : Nat)
  | affine (cell : Cell)
  | prob (cell : Cell)
  | diff (cell : Cell)
  | ds (cell : Cell)
  | packed (grad : Bool) (cell : Cell)
  deriving DecidableEq, Repr, Inhabited

structure State where
  file : Array Value := Array.replicate 256 .lost
  predicate : Option Nat := none
  issued : Nat := 0
  covered : Nat := 0

def State.get (s : State) (i : Nat) : Value :=
  if i < 256 then .lost else s.file[i-256]?.getD .lost

-- Read facts from the companion address/reduction interpreter.
structure Facts where
  zero : Nat → Bool
  gain : Nat → Bool
  offset : Nat → Bool → Bool
  negInf : Nat → Bool
  minusZero : Nat → Bool
  writesVcc : Bool

def count (k : Nat) := if k == 0 then 32 else if k == 1 then 128 else 96

def Complete (k : Nat) (s : State) : Prop :=
  s.issued = 2 * count k ∧ s.covered = 2^(2 * count k) - 1

instance (k s) : Decidable (Complete k s) := by unfold Complete; infer_instance

-- Each output cell selects a query statistic. dK/dV reduce over
-- queries (the B axis), dQ retains the queries on the A axis.
def row (k : Nat) (x : Cell) :=
  if k == 1 then 16*x.visit + 4*x.slot + x.stripe else x.half

def globalRead (k pc w y visit i : Nat) : Value := Id.run do
  let pairs := match k with
    | 0 => [(138,1),(139,1)]
    | 1 => [(285,1),(286,1),(292,1),(293,1),(295,3),(296,3),(297,5),(298,5)]
    | _ => [(278,3),(279,3),(285,17),(287,17),(289,25),(291,25),(294,3),(295,3)]
  let n := pairs.idxOf (pc,y%256)
  if n < pairs.length && w == 0xdc5c8000+64*(n%2) && y/256%65536 == 0x7f00 then
    return .left (n >= 4) (n/2%2) (n%2*2+i/2) (i%2)
  let a := y%2^24
  if k == 1 then
    if 299 ≤ pc && pc < 303 && a == 0x100001 && w == 0xdc5c8000+64*(pc-299) then
      return .lse (4*(pc-299)+i)
    if 748 ≤ pc && pc < 752 && a == 0x1000b1 && w == 0xdc5c9f00+64*(pc-748) then
      return .lse (16*(visit+1)+4*(pc-748)+i)
    if 608 ≤ pc && pc < 612 && a == 0x1400b1 && w == 0xdc5c8000+64*(pc-608) then
      return .delta (16*visit+4*(pc-608)+i)
  if k == 2 && w == 0xdc508000+256*((pc-297)%2) then
    if 297 ≤ pc && pc < 299 && a == 1 then return .lse (pc-297)
    if 299 ≤ pc && pc < 301 && a == 0xc0001 then return .delta (pc-299)
  return .lost

def lds (k pc w y visit i : Nat) : Value := Id.run do
  let off := w%65536
  let addr := y%2^24
  unless off%1024 == 0 do return .lost
  if w/65536 == 0xd9fe then
    let dp := (k == 1 && pc >= 852) || (k == 2 && pc >= 607)
    unless addr == [45,135,74][k]! && off/8192 == (if dp && k == 2 then 1 else 0) do
      return .lost
    return .right dp visit (off/1024%4) (off/4096%2*2+i/2) (i%2)
  if w/65536 == 0xd9f0 && addr == [46,140,74][k]! && off < 8192 then
    let grad := (k == 1 && pc >= 992) || k == 2
    return .trans grad visit (off/1024%2*2+i/2) (off/2048) (i%2)
  return .lost

def pack (x z : Value) : Value := Id.run do
  let some (grad,a,b) := (match x,z with
    | .prob l,.prob r => some (false,l,r)
    | .ds l,.ds r => some (true,l,r)
    | _,_ => none) | return .lost
  unless a.stripe%2 = 0 ∧ b = {a with stripe := a.stripe+1} do return .lost
  return .packed grad a

def narrow (s : State) (f : Facts) (k w y : Nat) : Value := Id.run do
  let op := w/2^25
  let b := w/512%256
  let x := s.get (w%512)
  let z := s.get (256+b)
  if op == 63 && b == 1 then return x
  if op == 63 && b == 32 then
    if let .affine t := x then return .prob t
  if op == 5 && w%512 == 255 && y == 0xbfb8aa3b then
    if let .lse r := z then return .neg r
  if op == 0 && f.minusZero (w%512) then
    if let .neg r := z then
      if s.predicate == some r then return .bias r
  if op == 2 then
    if let .dot true t 4 := x then
      if z = .delta (row k t) then return .diff t
  if op == 5 then
    if let .diff t := x then
      if z = .prob t then return .ds t
    if let .diff t := z then
      if x = .prob t then return .ds t
  return .lost

def wide (s : State) (f : Facts) (k pc w y visit i : Nat) : Value := Id.run do
  let a := y%512
  let b := y/512%512
  let c := y/2^18%512
  if w/256 == 0xd39340 && y/2^27 == 3 && f.gain (b+i) then
    if let .dot false t 4 := s.get (a+i) then
      if k == 0 then
        if f.offset (c+i) (t.visit == 1) then return .affine t
      else if s.get (c+i) = .bias (row k t) then return .affine t
  if w/256 == 0xd21300 && y < 2^18 then return pack (s.get a) (s.get b)
  if w/65536 == 0xdc5c || w/65536 == 0xdc50 then return globalRead k pc w y visit i
  return lds k pc w y visit i

-- Assign an independent bit to every 16x16x16 issue in every pass.
-- Both halves of each BF16 input and all four accumulator words must agree.
def issue (s : State) (f : Facts) (k pc w y visit : Nat) : Option State := do
  let a := y%512
  let b := y/512%512
  let c := y/2^18
  let d := w%256
  guard (w/256 == 0xffd400 && visit < 2 && c >= 256 && c <= 508 && d <= 252)
  let mut out := s.file
  let mut key := 0
  match s.get a, s.get b with
  | .left dp h part 0, .right phase v stripe p 0 =>
    guard (dp == phase && visit == v && part == p)
    guard (s.get (a+1) = .left dp h part 1 ∧ s.get (b+1) = .right dp v stripe p 1)
    for i in [:4] do
      let t : Cell := ⟨v,h,stripe,i⟩
      if part == 0 then guard (f.zero (c+i))
      else guard (s.get (c+i) = .dot dp t part)
      out := out.set! (d+i) (.dot dp t (part+1))
    key := (if dp then 32 else 0) + h*16 + stripe*4 + part
  | .packed grad t, .trans phase v stripe part 0 =>
    guard (grad == phase && t.visit == v && v == visit && part == t.slot && t.stripe == 0)
    guard (s.get (a+1) = .packed grad {t with stripe := 2} ∧
           s.get (b+1) = .trans grad v stripe part 1)
    let base := if k == 0 then (if visit == 0 then 398 else 629)
                else if k == 1 then (if grad then 995 else 785) else 744
    let pos := if k == 0 then stripe + stripe/2
               else if stripe < 2 then 2*t.half + stripe else 7 - 2*t.half + stripe%2
    guard (pc == base + (if k == 0 then 10 else 14)*part + pos)
    guard ((k != 0 || (!grad && t.half == 0)) && (k != 2 || grad))
    for i in [:4] do out := out.set! (d+i) .lost
    key := (if k == 0 then 16 else if k == 1 && grad then 96 else 64) +
      t.half*16 + stripe*4 + part
  | _,_ => none
  let bit := visit*count k + key
  guard (key < count k && !s.covered.testBit bit)
  return {s with file := out, covered := s.covered ||| (1 <<< bit), issued := s.issued+1}

def step (s : State) (f : Facts) (k pc w y : Nat) : Option State := do
  let hi := w/65536
  let op := w/2^25
  let sub := w/512%256
  let visit := s.issued / count k
  let mut pred := if f.writesVcc then none else s.predicate
  let mut out := s.file
  if op < 64 then
    if op == 62 then
      pred := none
      if w/2^17 == 0x3e4d && f.negInf (w%512) then
        if let .lse r := s.get (256+sub) then pred := some r
    else if !(op == 63 && sub == 2) then
      let d := w/2^17%256
      out := out.set! d (narrow s f k w y)
      if op == 63 && sub == 56 then
        guard (d < 255)
        out := out.set! (d+1) .lost
  else if hi == 0xffd4 then
    return ← issue s f k pc w y visit
  else
    let load := [0xdc48,0xdc50,0xdc5c,0xd87e,0xd9f0,0xd9fe].contains hi
    if load || hi/256 == 0xd1 || hi/256 == 0xd2 || hi/256 == 0xd3 then
      let d := if load then y/2^24 else w%256
      let n := if [0xdc5c,0xd9f0,0xd9fe].contains hi then 4
               else if [0xd1e8,0xd28f,0xd393,0xd394,0xd395].contains hi then 2 else 1
      guard (d+n <= 256)
      for i in [:n] do out := out.set! (d+i) (wide s f k pc w y visit i)
  return { s with file := out, predicate := pred }

theorem covers {k : Nat} {s : State} (h : Complete k s) {i : Nat} (lt : i < 2*count k) :
    s.covered.testBit i = true := by
  rw [h.2, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true lt

end Hcu.Attention.Operands
