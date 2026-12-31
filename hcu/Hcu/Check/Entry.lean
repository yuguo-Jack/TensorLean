import Hcu.Check.Address
import Hcu.Check.Exec
import Hcu.Check.RowMax
import Hcu.Check.Operands
import Hcu.Check.Fetch

/-!
Replay the address slice from instruction zero. Scalar branching uses the
same Dense state as the barrier checker. A file cell names a symbolic
value, never a guessed runtime register. Unsupported writes kill their
entire destination. Pending parameter words are unusable until LGKM(0).
-/
namespace Hcu.Attention.Entry
open Output

-- Keep the whole accumulator history per lane, including the two
-- dynamic visits to the same backward PC and any forward rescaling.
inductive Factor | plain | scale | normalize deriving Inhabited, DecidableEq, Repr
structure Component where
  factor : Factor
  history : History.Chain
  slot : Nat
  deriving Inhabited, DecidableEq, Repr

inductive Tag
  | lseLo | lseHi | lseScale | lengthQ | layout | quarter
  | normalMin | logFix | logTest | adjustPower | adjustLog | raised
  | logRaised | logD | scaledLSE | posInf | lseValue
  | ones | one | headRows | remain | leaderMask | legalMask | selected
  | headBytes | tileBytes | rowBytes | firstLo | firstHi | nextLo | nextHi
  | lastLo | lastHi | addressLo | addressHi | carry (step : Nat)
  | lost | zero | kernLo | kernHi | group | head | tid | first
  | leader | waveBytes (stride base : Nat) | displ | nonNegOne
  | scaledTid | ldsAddr (base : Nat)
  | shr2 | shr3 | lo | hi | row | tile | rowStride | headStride
  | component (source : Component)
  | lowCount | lane | waveSize | inWave | toggled (high : Bool) | bytes (high : Bool)
  | maxima (s : RowMax.Support) | waiting (s : RowMax.Support)
  | negInf | negativeZero | testMax (merged : Bool)
  | negScaled (merged : Bool) | offset (merged : Bool)
  | shifted (s : RowMax.Support) | terms (s : RowMax.Support) | sumPending (s : RowMax.Support)
  | safeMax | scaledMax | log2e | sinkPending | sinkHalf | sinkWord | sinkShift | sinkExp
  | difference | logScale | scaledDiff | weight
  | scale | denominator | reciprocal | testZero | guardRcp
  | lowWord (a : Component) | highWord (b : Component)
  | packed (a b : Component)
  | ptrLo (p : Port) | ptrHi (p : Port) | pending (off : Nat)
  deriving Inhabited, DecidableEq, Repr

abbrev File := Array Tag

def reg (f : File) (i : Nat) : Tag :=
  if i == 128 then .zero else f[i]?.getD .lost

def initial (k : Nat) : File := Id.run do
  let mut f := Array.replicate 512 Tag.lost
  f := (f.set! 4 .kernLo).set! 5 .kernHi
  f := (f.set! 6 (if k == 0 then .group else .zero)).set! 7 .head
  return (f.set! 8 .zero).set! 256 .tid

-- Dense b=0, H=2, D=64. Strides are in elements. Pointer halves
-- remain symbolic and are instantiated independently for every port.
def param : Nat → Tag
  | 0xa0 => .lseLo
  | 0xa4 => .lseHi
  | 0xb4 => .lengthQ
  | 0xd8 => .lseScale
  | 0x1d0 => .scale
  | 0x228 => .layout
  | 0xdc => .logScale
  | 0x70 => .ptrLo .out
  | 0x74 => .ptrHi .out
  | 0x288 => .ptrLo .dq
  | 0x28c => .ptrHi .dq
  | 0x290 => .ptrLo .dk
  | 0x294 => .ptrHi .dk
  | 0x298 => .ptrLo .dv
  | 0x29c => .ptrHi .dv
  | 0x88 | 0x2e8 | 0x2f0 | 0x2f8 => .rowStride
  | 0x90 | 0x300 | 0x308 | 0x310 => .headStride
  | 0x8c | 0x94 | 0x2ec | 0x2f4 | 0x2fc | 0x304 | 0x30c | 0x314 => .zero
  | _ => .lost

def release : Tag → Tag
  | .pending off => param off
  | .waiting s => .maxima s
  | .sumPending s => .terms s
  | t => t

def scalar (f : File) (w y : Nat) (mask : Nat) : File := Id.run do
  let hi := w/65536
  let d := hi%128
  let op := hi-d
  let x := reg f (w%256)
  let b := w/256%256
  let z := reg f b
  let mut a := f
  if mask%2^128 != 0 then
    for i in [:128] do
      if mask.testBit i then a := a.set! i .lost
  -- Slot 254 is reserved for the scalar predicate (not a source SGPR).
  if mask.testBit 128 then a := a.set! 254 .lost
  if op == 0x9280 && b == 255 && y == 0x80008 && decide (x = .layout) then a := a.set! d .layout
  if op == 0x8e00 && b == 134 && decide (x = .group) then a := a.set! d .tile
  if op == 0x8f00 && b == 134 && decide (x = .first) then a := a.set! d .leader
  if op == 0x8e00 then
    if b == 138 && decide (x = .leader) then a := a.set! d (.waveBytes 1024 0)
    if b == 131 && decide (x = .first) then a := a.set! d (.waveBytes 512 0)
  if op == 0x8600 && b == 255 && y == 0x7ffffe00 && decide (x = .waveBytes 512 0) then
    a := a.set! d x
  if op == 0x8100 && b == 255 && y == 8192 && decide (x = .zero) then a := a.set! d .displ
  if hi == 0xbf07 && b == 193 && decide (x = .displ) then a := a.set! 254 .nonNegOne
  if op == 0x8500 && b == 128 then
    if x = .zero then a := a.set! d .zero
    if x = .displ ∧ reg f 254 = .nonNegOne then a := a.set! d x
  if let .waveBytes stride base := x then
    if op == 0x8100 then
      if z = .zero then a := a.set! d x
      if z = .displ then a := a.set! d (.waveBytes stride (base+8192))
      if b == 255 && [2048,4096,6144].contains y then
        a := a.set! d (.waveBytes stride (base+y))
    if w/256 == 0xbefc00 then a := a.set! 124 x
  if [0xc002,0xc006,0xc00a,0xc00e,0xc012].contains hi then
    if w%64 == 2 && decide (reg f 4 = .kernLo ∧ reg f 5 = .kernHi) then
      for i in [:(1 <<< (hi/4%8))] do
        a := a.set! (w/64%128+i) (.pending (y+4*i))
  else if op == 0xbe80 && b == 0 then
    if w%256 == 255 && y == 0x800000 then a := a.set! d .normalMin
    if w%256 == 255 && y == 0xff800000 then a := a.set! d .negInf
    if w%256 == 255 && y == 0x3fb8aa3b then a := a.set! d .log2e
    if x = .logScale then a := a.set! d .logScale
    if x = .head then a := a.set! d .head
    if x = .zero then a := a.set! d .zero
  else if op == 0x9000 && b == 159 then
    if x = .zero ∨ x = .head ∨ x = .group then a := a.set! d .zero
  else if op == 0x8e00 && b == 135 && decide (x = .zero) then
    a := a.set! d .zero
  else if op == 0x8e80 && b == 134 && decide (x = .group ∧ reg f (w%256+1) = .zero) then
    a := (a.set! d .tile).set! (d+1) .zero
  else if op == 0x9200 || op == 0x9600 then
    if x = .zero ∨ z = .zero then a := a.set! d .zero
  else if op == 0x8100 && decide (x = .zero ∧ z = .zero) then
    a := a.set! d .zero
  return a

def adjust (op : Factor) : Tag → Tag
  | .component ⟨.plain,h,j⟩ => .component ⟨op,h,j⟩
  | _ => .lost

def append (slot : Nat) (action : History.Action) : Tag → Tag
  | .zero => .component ⟨.plain,[action],slot⟩
  | .component ⟨.plain,h,j⟩ =>
      if j = slot then .component ⟨.plain,h ++ [action],slot⟩ else .lost
  | _ => .lost

def rescale : Tag → Tag
  | .component ⟨.plain,h,j⟩ => .component ⟨.plain,h ++ [.rescale],j⟩
  | _ => .lost

def support : Tag → Option RowMax.Support
  | .component ⟨.plain,h,j⟩ => RowMax.one h j
  | .maxima s => some s
  | _ => none

def maximum (x y : Tag) : Tag :=
  match support x, support y with
  | some l, some r => .maxima (RowMax.merge l r)
  | _,_ => .lost

def sumTag (x y : Tag) : Tag :=
  match x,y with
  | .zero,.terms s | .terms s,.zero => .terms s
  | .terms s,.terms t =>
    if RowMax.disjoint s t then .terms (RowMax.merge s t) else .lost
  | _,_ => .lost

def shiftScore (x y z : Tag) : Tag := Id.run do
  unless y = .logScale do return .lost
  let .offset second := z | return .lost
  let .component ⟨.plain,h,j⟩ := x | return .lost
  let some s := RowMax.one h j | return .lost
  unless (decide (s.a ≥ 65536)) = second do return .lost
  return .shifted s

def scalarSum (pc : Nat) (x z : Tag) : Tag := Id.run do
  -- sink-enabled and ordinary paths share the same row sum.
  if pc == 719 && decide (x = .terms RowMax.total ∧ z = .sinkExp) then
    return .denominator
  let result := sumTag x z
  if pc == 757 && decide (result = .terms RowMax.total) then return .denominator
  return result

def nonlinear (f : File) (w op sub : Nat) (x z : Tag) : Option Tag := do
  if op == 63 && sub == 44 && w%512 == 129 then return .negativeZero
  if op == 0 then
    if let .testMax b := reg f 106 then
      if reg f 107 = .testMax b then
        if x = .negativeZero ∧ z = .negScaled b then return .offset b
        if b && decide (x = .zero ∧ z = .maxima RowMax.both) then return .safeMax
  if op == 63 && sub == 1 then
    if let .offset _ := x then return x
  if op == 63 && sub == 32 then
    if let .shifted s := x then return .terms s
    if x = .sinkShift then return .sinkExp
  if op == 5 && decide (x = .weight ∧ z = .terms ⟨65535,0,0,0⟩) then
    return .terms ⟨65535 <<< 32,0,0,0⟩
  if op == 5 && decide (x = .logScale ∧ z = .safeMax) then return .scaledMax
  if op == 18 && w%512 == 144 && decide (z = .sinkHalf) then return .sinkWord
  none

def wideSum (f out : File) (w y d : Nat) : File := Id.run do
  let mut a := out
  if w/256 == 0xd10500 && y/2^18 == 0x1000 && decide (reg f (y/512%512) = .logScale) then
    if let .maxima s := reg f (y%512) then
      if s = RowMax.first ∨ s = RowMax.both then
        a := a.set! (256+d) (.negScaled (decide (s = RowMax.both)))
  if w/256 == 0xd39340 && y/2^27 == 3 then
    for i in [:2] do
      let tag := shiftScore (reg f (y%512+i)) (reg f (y/512%512+i)) (reg f (y/2^18%512+i))
      a := a.set! (256+d+i) tag
  if w/256 == 0xd39440 && y/2^18 == 0x600 then
    for i in [:2] do
      a := a.set! (256+d+i) (sumTag (reg f (y%512+i)) (reg f (y/512%512+i)))
  if w == 0xdc488000 && y == 0x4000004 && decide (reg f 260 = .zero) then
    a := a.set! 260 .sinkPending
  if w == 0xd1cb0004 && y == 0x841c0104 &&
      decide (reg f 260 = .sinkWord ∧ reg f 0 = .log2e ∧ reg f 263 = .scaledMax) then
    a := a.set! 260 .sinkShift
  return a

def reduceRow (f : File) (w op : Nat) (x z : Tag) : Option Tag := do
  if op == 19 && decide (z = .lane) then
    if w%512 == 191 then return .lane
    if w%512 == 192 then return .zero
  if op == 52 && w%512 == 192 && decide (z = .zero) then
    return .waveSize
  if op == 21 && decide (z = .lane) && (w%512 == 160 || w%512 == 144) then
    return (.toggled (w%512 == 160))
  if op == 0 && decide (reg f 106 = .inWave ∧ reg f 107 = .inWave) then
    if let .toggled high := z then return (.toggled high)
  if op == 18 && w%512 == 130 then
    if let .toggled high := z then return (.bytes high)
  -- Maxima carry exact score support through both exchanges. Only
  -- a complete first and merged row can feed the online correction.
  if op == 11 then return (maximum x z)
  if op == 2 && decide (x = .maxima RowMax.first ∧ z = .maxima RowMax.both) then
    return .difference
  if op == 5 && decide (x = .logScale ∧ z = .difference) then
    return .scaledDiff
  if op == 63 && w/512%256 == 32 && decide (x = .scaledDiff) then
    return .weight
  none

def vector (pc : Nat) (f a : File) (w y : Nat) : File := Id.run do
  let op := w/2^25
  let sub := w/512%256
  let hi := w/65536
  if op < 64 then
    let d := w/2^17%256
    if op == 62 then
      if w/2^17 == 0x3e44 && decide (reg f (w%512) = .normalMin ∧ reg f (256+sub) = .denominator) then
        return (a.set! 106 .logTest).set! 107 .logTest
      if w/2^17 == 0x3e4d && decide (reg f (w%512) = .negInf) then
        if let .maxima s := reg f (256+sub) then
          let b := decide (s = RowMax.both)
          if b || decide (s = RowMax.first) then
            return (a.set! 106 (.testMax b)).set! 107 (.testMax b)
      if w/2^17 == 0x3ec1 && decide (reg f (256+sub) = .waveSize) then
        if let .toggled _ := reg f (w%512) then
          return (a.set! 106 .inWave).set! 107 .inWave
      return a
    let x := reg f (w%512)
    let z := reg f (256+sub)
    if op == 63 && sub == 2 then
      return if x = .tid then a.set! d .first else a
    let mut out := a.set! (256+d) .lost
    if op == 63 && sub == 56 then out := out.set! (257+d) .lost
    if op == 19 && w%512 == 176 && decide (z = .tid) then return out.set! (256+d) .quarter
    if op == 63 && sub == 1 && w%512 == 255 then
      if y == 0xc1b17218 then return out.set! (256+d) .logFix
      if y == 0x7f800000 then return out.set! (256+d) .posInf
    if op == 0 && decide (x = .zero ∧ z = .logFix ∧ reg f 106 = .logTest ∧ reg f 107 = .logTest) then
      return out.set! (256+d) .adjustLog
    if op == 63 && sub == 33 && decide (x = .raised) then return out.set! (256+d) .logRaised
    if op == 59 then
      if w%512 == 255 && y == 0x3f317218 &&
          decide (reg f (256+d) = .adjustLog ∧ z = .logRaised) then return out.set! (256+d) .logD
      if decide (reg f (256+d) = .logD ∧ x = .lseScale ∧ (z = .maxima RowMax.both ∨ z = .safeMax)) then
        return out.set! (256+d) .scaledLSE
    if op == 18 && w%512 == 132 && decide (z = .tid) then return out.set! (256+d) .scaledTid
    if op == 19 && w%512 == 255 && y == 0x3f0 && decide (z = .scaledTid) then
      return out.set! (256+d) (.ldsAddr 0)
    if op == 52 && decide (z = .ldsAddr 0) then
      if w%512 == 128 then return out.set! (256+d) z
      if w%512 == 255 && y == 8192 then return out.set! (256+d) (.ldsAddr 8192)
    if let some t := nonlinear f w op sub x z then return out.set! (256+d) t
    if let some t := reduceRow f w op x z then return out.set! (256+d) t
    if op == 63 && sub == 56 && w%512 < 127 then
      if x = .logScale ∧ reg f (w%512+1) = .logScale then
        return (out.set! (256+d) .logScale).set! (257+d) .logScale
      if x = .zero ∧ reg f (w%512+1) = .zero then
        return (out.set! (256+d) .zero).set! (257+d) .zero
    if op == 63 && sub == 1 then
      if x = .zero ∨ x = .weight ∨ x = .maxima RowMax.first then return out.set! (256+d) x
    if op == 1 then return out.set! (256+d) (scalarSum pc x z)
    if op == 63 && sub == 34 && decide (x = .denominator) then
      return out.set! (256+d) .reciprocal
    if op == 63 && sub == 1 && decide (x = .guardRcp) then
      return out.set! (256+d) .guardRcp
    if op == 5 && decide (x = .guardRcp) then return out.set! (256+d) (adjust .normalize z)
    if op == 5 && decide (x = .scale) then return out.set! (256+d) (adjust .scale z)
    if op == 63 && sub == 83 then
      if w%512 == 249 && y/256 == 0x605 then
        if let .component source := reg f (256+y%256) then
          return out.set! (256+d) (.highWord source)
      else if w%512 ≥ 256 then
        if let .component source := x then return out.set! (256+d) (.lowWord source)
    if op == 20 && w%512 == 249 && y/256 == 0x40606 then
      if let .highWord right := reg f (256+y%256) then
        if let .lowWord left := z then return out.set! (256+d) (.packed left right)
    if op == 63 && sub == 1 && decide (x = .shr3) then return out.set! (256+d) .shr3
    if op == 16 && decide (z = .tid) then
      if w%512 == 130 then return out.set! (256+d) .shr2
      if w%512 == 131 then return out.set! (256+d) .shr3
    if op == 19 then
      if w%512 == 143 && decide (z = .tid) then return out.set! (256+d) .lo
      if w%512 == 176 && decide (z = .shr2) then return out.set! (256+d) .hi
    if op == 20 && decide (x = .hi ∧ z = .lo) then return out.set! (256+d) .row
    return out
  if hi == 0xd04a && y == 0x20880 && decide (reg f 260 = .denominator) then
    return (a.set! (w%256) .testZero).set! (w%256+1) .testZero
  let some (d,n) := Pipeline.destination w y | return a
  let mut out := a
  for i in [:n] do out := out.set! (256+d+i) .lost
  out := wideSum f out w y d
  if w/256 == 0xd10000 && y == 0x1a94080 && decide (reg f 106 = .logTest ∧ reg f 107 = .logTest) then
    out := out.set! (256+d) .adjustPower
  if w/256 == 0xd28800 && y < 2^18 &&
      decide (reg f (y%512) = .denominator ∧ reg f (y/512) = .adjustPower) then
    out := out.set! (256+d) .raised
  if w/256 == 0xd10000 && y < 2^18 && decide (reg f (y%512) = .scaledLSE ∧
      reg f (y/512) = .posInf ∧ reg f 0 = .testZero ∧ reg f 1 = .testZero) then
    out := out.set! (256+d) .lseValue
  if w/256 == 0xd28c00 && y == 0x100c1 then out := out.set! (256+d) .lowCount
  if w/256 == 0xd28d00 && y%512 == 193 && decide (reg f (y/512) = .lowCount) then
    out := out.set! (256+d) .lane
  if w/256 == 0xd1d300 && y < 2^27 then
    let pair := maximum (reg f (y%512)) (reg f (y/512%512))
    out := out.set! (256+d) (maximum pair (reg f (y/2^18)))
  if w == 0xd87e0000 && y/65536%256 == 0 then
    if let .bytes high := reg f (256+y%256) then
      if let .terms s := reg f (256+y/256%256) then
        out := out.set! (256+d) (.sumPending (RowMax.swap s high))
      if let some s := support (reg f (256+y/256%256)) then
        out := out.set! (256+d) (.waiting (RowMax.swap s high))
  if w/256 == 0xffd400 then
    let l := y%512
    let r := y/512%512
    let acc := y/2^18
    if l ≥ 256 && l < 511 && r ≥ 256 && r < 511 && acc ≥ 256 && acc ≤ 508 then
      let action := History.Action.mac pc (l-256) (r-256)
      for i in [:4] do out := out.set! (256+d+i) (append i action (reg f (acc+i)))
  if w/256 == 0xd10000 && y/512 == 242 && decide (reg f (y%512) = .reciprocal ∧
      reg f 0 = .testZero ∧ reg f 1 = .testZero) then
    out := out.set! (256+d) .guardRcp
  if w/256 == 0xd39540 && y/2^18 == 0x600 then
    let x := y%512
    let z := y/512%512
    for i in [:2] do
      if reg f (z+i) = .weight then
        out := out.set! (256+d+i) (rescale (reg f (x+i)))
      if reg f (z+i) = .guardRcp then
        out := out.set! (256+d+i) (adjust .normalize (reg f (x+i)))
  return out

def update (f : File) (w y : Nat) (pc : Nat := 0) : Option File := do
  if Raw.branch w || w == 0xbf8a0000 then return f
  if w == 0xbf8cc07f then return f.map release
  if w == 0xbf8c0f70 then return f.map fun t => if t = .sinkPending then .sinkHalf else t
  let mask ← Dense.clobber w
  return vector pc f (scalar f w y mask) w y

structure State where
  pc : Nat
  control : Dense.State
  file : File
  saved : Option File
  log : List (Nat × Tag)
  sources : Operands.State
  fetch : Fetch.State

def start (k x : Nat) : State := ⟨0, Dense.initial x, initial k, none, [], {}, {}⟩

inductive Move
  | step (t : State)
  | fork (a b : State)

def known (f : File) (i : Nat) : Fetch.Word :=
  match reg f i with
  | .zero => Fetch.lit 0
  | .head => .val {head := 1}
  | .group => .val {group := 1}
  | .first => .val {wave := 64}
  | .tile => .val {group := 64}
  | .lo => .val {low := 1}
  | .hi => .val {high := 1}
  | .row => .val {low := 1,high := 1}
  | _ => .lost

-- Full EXEC holds on entry to the statistics arm (checked by Exec.Full).
-- The dense ABI has zero packed layout flags. Use symbolic equal halves
-- for the all-zero and all-one masks. Keep the row selector separate.
def maskTag (f : File) (i : Nat) : Tag :=
  if i == 193 then .ones
  else if i == 128 then .zero
  else if i < 127 && decide (reg f i = reg f (i+1)) then reg f i else .lost

def pairTag (a : File) (i : Nat) (x : Tag) := (a.set! i x).set! (i+1) x

def statUpdate (f a : File) (w y : Nat) : File := Id.run do
  let d := w/65536%128
  let op := w/65536-d
  let i := w%256
  let j := w/256%256
  let x := reg f i
  let z := reg f j
  let u := maskTag f i
  let v := maskTag f j
  let b := reg f 254
  if w/65536 == 0xbf0d && j == 128 && decide (x = .layout) then return a.set! 254 .zero
  if op == 0x8580 && decide (b = .zero) then return pairTag a d v
  if op == 0x8500 && decide (b = .zero) then return a.set! d z
  if op == 0x8880 && j == 193 then
    if decide (u = .zero) then return pairTag a d .ones
    if decide (u = .ones) then return pairTag a d .zero
  if op == 0x8680 then
    if decide (u = .zero) || decide (v = .zero) then return (pairTag a d .zero).set! 254 .zero
    if decide (u = .ones) && decide (v = .ones) then return (pairTag a d .ones).set! 254 .one
    if decide (u = .leaderMask) && decide (v = .legalMask) then return pairTag a d .selected
  if op == 0xbe80 then
    if j == 1 then return pairTag a d u
    if j == 0 then
      if i == 129 then return a.set! d .one
      if decide (x = .lengthQ) then return a.set! d x
    if j == 32 && decide (u = .selected) then return pairTag a 126 .selected
  if op == 0x9200 then
    if decide (x = .lengthQ) && decide (z = .head) then return a.set! d .headRows
    if decide (x = .one) && decide (z = .tile) then return a.set! d .tile
  if op == 0x8100 && decide (x = .headRows) && decide (z = .zero) then return a.set! d .headRows
  if op == 0x8180 && decide (x = .lengthQ) && decide (z = .tile) then return a.set! d .remain
  if w/2^17 == 0x3eca && w%512 == 128 && decide (reg f (256+w/512%256) = .quarter) then
    return pairTag a 106 .leaderMask
  if w/256 == 0xd0c400 && y < 2^18 && decide (reg f (y%512) = .remain) && decide (reg f (y/512) = .row) then
    return pairTag a (w%256) .legalMask
  if w/256 == 0xd28500 && y < 2^18 && decide (reg f (y%512) = .one) && decide (reg f (y/512) = .row) then
    return a.set! (256+w%256) .row
  if op == 0x9000 && j == 159 && (decide (x = .headRows) || decide (x = .tile)) then return a.set! d .zero
  if op == 0x8e80 && j == 130 && decide (reg f (i+1) = .zero) then
    if decide (x = .headRows) then return (a.set! d .headBytes).set! (d+1) .zero
    if decide (x = .tile) then return (a.set! d .tileBytes).set! (d+1) .zero
    if decide (x = .zero) then return pairTag a d .zero
  if op == 0x8000 then
    if decide (x = .lseLo) && decide (z = .zero) then return (a.set! d .firstLo).set! 254 (.carry 0)
    if decide (x = .firstLo) && decide (z = .headBytes) then return (a.set! d .nextLo).set! 254 (.carry 1)
    if decide (x = .nextLo) && decide (z = .tileBytes) then return (a.set! d .lastLo).set! 254 (.carry 2)
  if op == 0x8200 && decide (z = .zero) then
    if decide (x = .lseHi) && decide (b = .carry 0) then return a.set! d .firstHi
    if decide (x = .firstHi) && decide (b = .carry 1) then return a.set! d .nextHi
    if decide (x = .nextHi) && decide (b = .carry 2) then return a.set! d .lastHi
  let dst := 256+w/2^17%256
  let src := reg f (w%512)
  let snd := reg f (256+w/512%256)
  if w/2^25 == 17 && w%512 == 159 && decide (snd = .row) then return a.set! dst .zero
  if w/256 == 0xd28f00 && y%512 == 130 && y < 2^18 &&
      decide (reg f (y/512) = .row) && decide (reg f (y/512+1) = .zero) then
    return (a.set! (256+w%256) .rowBytes).set! (257+w%256) .zero
  if w/2^25 == 63 && w/512%256 == 1 && decide (src = .lastHi) then return a.set! dst .lastHi
  if w/2^25 == 25 && decide (src = .lastLo) && decide (snd = .rowBytes) then
    return pairTag (a.set! dst .addressLo) 106 (.carry 3)
  if w/2^25 == 28 && decide (src = .lastHi) && decide (snd = .zero) && decide (maskTag f 106 = .carry 3) then
    return a.set! dst .addressHi
  return a

def statBranch (f : File) (w : Nat) : Option Bool := do
  let mode := w/65536
  if mode == 0xbf88 && decide (reg f 126 = .selected) && decide (reg f 127 = .selected) then
    -- Each of four waves has exactly sixteen active lanes (LSE.writers).
    return false
  if mode == 0xbf86 then
    if decide (maskTag f 106 = .ones) then return false
    if decide (maskTag f 106 = .zero) then return true
  if mode == 0xbf84 || mode == 0xbf85 then
    if decide (reg f 254 = .zero) then return mode == 0xbf84
    if decide (reg f 254 = .one) then return mode == 0xbf85
  none

def propose (k : Nat) (c : Raw.Code) (p : Dense.Program) (g : Sync.Graph) (s : State) : Option Move := do
  let node ← g[s.pc]?
  let (i,j) ← match node with
    | .halt => none
    | .edge i j => some (i,j)
    | .barrier i => some (i,i)
  let saved := if s.pc == (Address.span k).1 then some s.file else s.saved
  let log := if Raw.fst c s.pc/4096 == 0xdc708 then
      (s.pc,reg s.file (256+Raw.snd c s.pc/256%256))::s.log else s.log
  let f ← update s.file (Raw.fst c s.pc) (Raw.snd c s.pc) s.pc
  let w := Raw.fst c s.pc
  let stat := k == 0 && s.pc >= 801 && s.pc <= 875
  if stat && s.pc == 875 then
    let y := Raw.snd c s.pc
    let a := 256+y%256
    guard (w == 0xdc708000 && y/65536 == 127 && decide (reg s.file a = .addressLo ∧
      reg s.file (a+1) = .addressHi ∧ reg s.file 126 = .selected ∧ reg s.file 127 = .selected))
  let f := if stat && s.pc == 801 then pairTag f 126 .ones else f
  let f := if stat then statUpdate s.file f w (Raw.snd c s.pc) else f
  let mask := (Dense.clobber w).getD 0
  let (seen,panel) ← Fetch.accept s.fetch k w (Raw.snd c s.pc)
  let (seen,statistic) ← Fetch.observe seen k w (Raw.snd c s.pc)
  let seen ← Fetch.bindPacket seen k w (Raw.snd c s.pc)
  let facts : Operands.Facts :=
    ⟨fun i => decide (reg s.file i = .zero), fun i => decide (reg s.file i = .logScale),
     fun i b => decide (reg s.file i = .offset b), fun i => decide (reg s.file i = .negInf),
     fun i => decide (reg s.file i = .negativeZero), mask.testBit 106 || mask.testBit 107,
     fun stride base => decide (reg s.file 124 = .waveBytes stride base),
     fun i base => decide (reg s.file i = .ldsAddr base),panel,statistic⟩
  let ctx : Fetch.Context :=
    ⟨known s.file, fun i => match reg s.file i with | .pending off => some off | _ => none,
      fun i => decide (reg s.file i = .tid), fun i => decide (reg s.file i = .shr2), mask,k⟩
  let fetch := if seen.packetsSeen.length < 2*Pipeline.length k ||
      seen.stats.length < Fetch.statCount k || seen.events.length < Fetch.count k then
      Fetch.step seen ctx w (Raw.snd c s.pc) else seen
  let sources ← Operands.step s.sources facts k s.pc w (Raw.snd c s.pc)
  let row ← p[s.control.ip]?
  guard (s.pc ≤ row.pc)
  if s.pc < row.pc then
    guard (i == j && i == s.pc+1)
    return .step ⟨i,s.control,f,saved,log,sources,fetch⟩
  match Dense.next p s.control with
  | .ok (.step t) =>
    let taken ← match row.action with
      | .test mode _ => (Dense.condition s.control.wave mode).toOption
      | _ => some false
    return .step ⟨if taken then j else i,t,f,saved,log,sources,fetch⟩
  | .ok (.fork a b) =>
    if stat then
      let take ← statBranch s.file w
      return .step ⟨if take then j else i,if take then b else a,f,saved,log,sources,fetch⟩
    return .fork ⟨i,a,f,saved,log,sources,fetch⟩ ⟨j,b,f,saved,log,sources,fetch⟩
  | _ => none

-- Independently validate the raw edge and the exact store trace before
-- accepting the symbolic update. A branch with one invalid arm fails.
def logs (c : Raw.Code) (i : Nat) := Raw.fst c i / 4096 == 0xdc708

def validStep (c : Raw.Code) (g : Sync.Graph) (s t : State) :=
  let pcs := s.log.map Prod.fst
  (g[s.pc]?.any fun node => match node with
    | .halt => false
    | .edge i j => t.pc == i || t.pc == j
    | .barrier i => t.pc == i) &&
  decide (t.log.map Prod.fst = if logs c s.pc then s.pc::pcs else pcs)

def advance (k : Nat) (c : Raw.Code) (p : Dense.Program) (g : Sync.Graph) (s : State) : Option Move :=
  match propose k c p g s with
  | none => none
  | some (.step t) => if validStep c g s t then some (.step t) else none
  | some (.fork a b) =>
    if validStep c g s a && validStep c g s b then some (.fork a b) else none

def Found (f : File) : Port → Prop
  | .out => reg f 48 = .ptrLo .out ∧ reg f 49 = .ptrHi .out ∧
      reg f 30 = .zero ∧ reg f 31 = .zero ∧ reg f 50 = .headStride ∧ reg f 51 = .zero ∧
      reg f 10 = .head ∧ reg f 11 = .zero ∧ reg f 2 = .rowStride ∧ reg f 3 = .zero ∧
      reg f 18 = .tile ∧ reg f 19 = .zero ∧ reg f 299 = .row ∧ reg f 300 = .shr3
  | .dk => reg f 28 = .ptrLo .dk ∧ reg f 29 = .ptrHi .dk ∧
      reg f 8 = .zero ∧ reg f 9 = .zero ∧ reg f 34 = .zero ∧ reg f 35 = .zero ∧
      reg f 58 = .zero ∧ reg f 59 = .zero ∧ reg f 44 = .headStride ∧ reg f 45 = .zero ∧
      reg f 10 = .head ∧ reg f 11 = .zero ∧ reg f 0 = .rowStride ∧ reg f 1 = .zero ∧
      reg f 389 = .hi ∧ reg f 388 = .lo ∧ reg f 390 = .shr3
  | .dv => reg f 30 = .ptrLo .dv ∧ reg f 31 = .ptrHi .dv ∧
      reg f 8 = .zero ∧ reg f 9 = .zero ∧ reg f 34 = .zero ∧ reg f 35 = .zero ∧
      reg f 58 = .zero ∧ reg f 59 = .zero ∧ reg f 46 = .headStride ∧ reg f 47 = .zero ∧
      reg f 10 = .head ∧ reg f 11 = .zero ∧ reg f 2 = .rowStride ∧ reg f 3 = .zero ∧
      reg f 389 = .hi ∧ reg f 388 = .lo ∧ reg f 390 = .shr3
  | .dq => reg f 2 = .ptrLo .dq ∧ reg f 3 = .ptrHi .dq ∧
      reg f 8 = .zero ∧ reg f 9 = .zero ∧ reg f 30 = .zero ∧ reg f 35 = .zero ∧
      reg f 52 = .headStride ∧ reg f 53 = .zero ∧ reg f 34 = .head ∧ reg f 31 = .zero ∧
      reg f 10 = .rowStride ∧ reg f 11 = .zero ∧ reg f 72 = .first ∧ reg f 327 = .lo ∧
      reg f 323 = .shr3

instance (f : File) (o : Port) : Decidable (Found f o) := by
  cases o <;> unfold Found <;> infer_instance

-- Columns 0..31 and 32..63 are supplied by different pairs of MMACs.
-- Component index is the dword-store offset within that half tile.
def firstPC : Port → Nat → Nat → Nat
  | .out,_,j => if j < 4 then 659 else 662
  | .dk,v,j => if v < 2 then (if j < 4 then 1037 else 1044)
               else (if j < 4 then 1039 else 1042)
  | .dv,v,j => if v < 2 then (if j < 4 then 827 else 834)
               else (if j < 4 then 829 else 832)
  | .dq,v,j => if v = 0 then (if j < 4 then 786 else 793)
               else (if j < 4 then 788 else 791)

def factor : Port → Factor
  | .out => .normalize
  | .dv => .plain
  | .dk | .dq => .scale

def expected (o : Port) (v j : Nat) : Tag :=
  let pc := firstPC o v j
  .packed ⟨factor o,History.schedule o pc,j%4⟩ ⟨factor o,History.schedule o (pc+1),j%4⟩

def seen (k : Nat) (c : Raw.Code) (s : State) (hit : Address.Hit) : Bool :=
  match Placement.version k hit.pc hit.addr with
  | none => false
  | some v =>
    let j := Raw.fst c hit.pc % 4096 / 16
    decide ((hit.pc,expected (Address.port k v) v j) ∈ s.log) &&
      s.log.countP (fun t => t.1 == hit.pc) == 1

def verify (k : Nat) (c : Raw.Code) (o : Port) (hs : List Address.Hit) (s : State) :=
  match s.saved with
  | none => false
  | some f => (k != 0 || (decide ((875,Tag.lseValue) ∈ s.log) &&
      s.log.countP (fun (t : Nat × Tag) => t.1 == 875) == 1)) && decide (Found f o) && hs.all (seen k c s) && decide (Operands.Complete k s.sources ∧ Fetch.Complete k s.fetch)

def run (c : Raw.Code) (p : Dense.Program) (g : Sync.Graph) (k : Nat)
    (choices : Nat → Bool) : Nat → State → Option State
  | 0, _ => none
  | fuel+1, s =>
    if s.pc == (Address.span k).2 then some s else
    match advance k c p g s with
    | none => none
    | some (.step t) => run c p g k choices fuel t
    | some (.fork a b) => run c p g k choices fuel (if choices fuel then b else a)

def check (c : Raw.Code) (p : Dense.Program) (g : Sync.Graph) (k : Nat)
    (o : Port) (hs : List Address.Hit) : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    if s.pc == (Address.span k).2 then verify k c o hs s else
    match advance k c p g s with
    | none => false
    | some (.step t) => check c p g k o hs fuel t
    | some (.fork a b) => check c p g k o hs fuel a && check c p g k o hs fuel b

theorem paths {c p g k o hs n s} (ok : check c p g k o hs n s = true) (choices) :
    ∃ f, run c p g k choices n s = some f ∧ verify k c o hs f = true := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [check] at ok
    rw [run]
    split
    · rename_i eq
      exact ⟨_,rfl,by simpa only [eq,↓reduceIte] using ok⟩
    · rename_i ne
      rw [ite_eq_right ne] at ok
      cases h : advance k c p g s with
      | none => simp [h] at ok
      | some m =>
        cases m with
        | step t => exact ih (by simpa only [h] using ok)
        | fork a b =>
          simp only [h,Bool.and_eq_true] at ok
          cases e : choices n
          · exact ih ok.1
          · exact ih ok.2

-- All untracked values may be arbitrary. In particular a .lost fact
-- can never be used to supply a zero address or a zero upper word.
def env (f : File) (base : Port → Nat) (s : Site) (other : Nat → Nat) (i : Nat) : Nat :=
  match reg f i with
  | .zero => 0
  | .group => s.x
  | .head => s.head
  | .tid => s.tid
  | .first => s.tid / 64 * 64
  | .shr2 => s.tid >>> 2
  | .shr3 => s.tid >>> 3
  | .lo => s.tid &&& 15
  | .hi => (s.tid >>> 2) &&& 48
  | .row => Placement.row false s.tid
  | .tile => 64*s.x
  | .rowStride => 128
  | .headStride => 64
  | .ptrLo o => base o % Raw.radix
  | .ptrHi o => base o / Raw.radix
  | _ => other i

theorem inputs {f o} (h : Found f o) (base : Port → Nat) (s : Site) (other) :
    Address.Live (env f base s other) (base o) s o ∧
    Address.Threads (env f base s other) s.tid o := by
  cases o <;> simp only [Found] at h <;>
    simp only [Address.Live,Address.Threads,Address.Small,Address.Holds,
      Address.eval,Address.pair,Nat.reduceAdd,env,h,true_and]

def casesFor : Nat → List (Port × Nat)
  | 0 => [(.out,0),(.out,1)]
  | 1 => [(.dk,0),(.dv,0)]
  | 2 => [(.dq,0)]
  | _ => []

def fuel := 4096

def accepts (c : Raw.Code) (p : Dense.Program) (k : Nat) : Bool :=
  match Sync.graph c, Address.replay c k with
  | some g, some hs => k < 3 && Dense.linked c p &&
      (casesFor k).all fun (o,x) => check c p g k o hs fuel (start k x)
  | _,_ => false

def Reached (c : Raw.Code) (p : Dense.Program) (k : Nat) (g : Sync.Graph)
    (o : Port) (s : Site) (choices : Nat → Bool) (f : File) (hit : Address.Hit) : Prop :=
  ∃ t, run c p g k choices fuel (start k s.x) = some t ∧ t.saved = some f ∧ Found f o ∧
    (hit.pc,expected o s.ver (Raw.fst c hit.pc % 4096 / 16)) ∈ t.log ∧
    t.log.countP (fun z => z.1 == hit.pc) = 1 ∧ Operands.Complete k t.sources ∧ Fetch.Complete k t.fetch ∧
    (k = 0 → (875,Tag.lseValue) ∈ t.log ∧ t.log.countP (fun z => z.1 == 875) = 1)

def Bound (c : Raw.Code) (p : Dense.Program) (k : Nat) :=
  ∃ g hs, Sync.graph c = some g ∧ Dense.linked c p = true ∧
    Address.replay c k = some hs ∧ hs.length = 8 * Placement.versions k ∧
    ∀ hit ∈ hs, ∀ v, Placement.version k hit.pc hit.addr = some v →
    ∀ s : Site, s.ver = v → Legal (Address.port k v) s →
    ∀ choices, ∃ f, Reached c p k g (Address.port k v) s choices f hit ∧
      ∀ (base : Port → Nat) (other : Nat → Nat), base (Address.port k v) + 32768 ≤ 2^64 →
      Address.Holds (env f base s other) hit.terms
        (vgpr (Address.port k v) (base (Address.port k v)) s)

theorem member {k v s} (hk : k < 3) (l : Legal (Address.port k v) s) :
    (Address.port k v,s.x) ∈ casesFor k := by
  have active := l.1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · have hx : s.x < 2 := active.1
    rcases (show s.x = 0 ∨ s.x = 1 by omega) with h|h <;> simp [Address.port,casesFor,h]
  · simp only [Address.port] at active ⊢
    split at active <;> rename_i h <;> simp [casesFor,h,active.1]
  · have hx : s.x = 0 := active.1
    simp [Address.port,casesFor,hx]

theorem certify {c p k} (ok : accepts c p k = true) (addr : Address.accepts c k = true) :
    Bound c p k := by
  unfold accepts at ok
  obtain ⟨hs,r,len,each⟩ := Address.bound addr
  cases e : Sync.graph c with
  | none => simp [e] at ok
  | some g =>
    simp only [e,r,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    refine ⟨g,hs,e,ok.1.2,r,len,?_⟩
    intro hit m v eq s ver l choices
    obtain ⟨t,done,found⟩ := paths (ok.2 _ (member ok.1.1 l)) choices
    unfold verify at found
    cases saved : t.saved with
    | none => simp [saved] at found
    | some f =>
      simp only [saved,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at found
      have stats : k = 0 → (875,Tag.lseValue) ∈ t.log ∧
          t.log.countP (fun z => z.1 == 875) = 1 := by
        intro h
        have v := found.1.1.1
        simpa [h] using v
      have tracked := found.1.2 hit m
      simp only [seen,eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at tracked
      refine ⟨f,⟨t,done,saved,found.1.1.2,by rw [ver]; exact tracked.1,tracked.2,found.2.1,found.2.2,stats⟩,?_⟩
      intro base other mem
      obtain ⟨live,th⟩ := inputs found.1.1.2 base s other
      exact (each hit m).2 v eq _ _ _ ver l mem live th

end Hcu.Attention.Entry
