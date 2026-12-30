import Hcu.Gfx.Order
import Hcu.Gfx.Product
import Hcu.Check.Store

namespace Hcu.Gfx
open Hcu.Masked

inductive Packet where
  | keep | zero | dots (first count : Nat)
  deriving Inhabited, BEq, DecidableEq, Repr

-- The load/store unit transfers four dwords. The granularity of the
-- conflict check is exact because misaligned requests are rejected.
structure Memory where
  lds : Array Vec := Array.replicate 2048 #[]
  published : Nat := 0
  writes : Nat := 0
  reads : Nat := 0
  -- A wave reads the snapshot published by the preceding rendezvous.
  -- Neither LDS nor output writes are visible through this interface.
  staged : Array (Nat × Vec) := #[]
  outputLog : Array (Nat × Packet) := #[]
  localOutput : Nat := 0
  rounds : List Order.Round := []
  machineStores : Array Packet := #[]
  tile : Option (Nat × Nat × Nat) := none
  jobs : List Grid.Tile := []
  mmacs : Nat := 0
  barriers : Nat := 0
  deriving Inhabited

def fetch (a : Input) (isB : Bool) (addr : Nat) : Result Vec := do
  let ptr := base (if isB then 3 else 2)
  let span := (if isB then a.n else a.shape.m)*a.k
  unless addr%16 == 0 && ptr ≤ addr && addr+16 ≤ ptr+2*a.groups*span do
    throw s!"global input bounds {addr}"
  let p := (addr-ptr)/2
  let e := p/span
  let v := p%span
  let (j,k) := if isB then Masked.unpack a.n v else (v/a.k,v%a.k)
  unless k%8 == 0 && k+8 ≤ a.k do throw "input crosses K"
  return #[.input isB e j k, .input isB e j (k+2), .input isB e j (k+4), .input isB e j (k+6)]

def publish (m : Memory) (addr : Nat) (v : Vec) : Result Memory := do
  let t := addr/16
  unless addr%16 == 0 && t < 2048 && v.size == 4 do throw "DS write bounds"
  if m.writes.testBit t || m.reads.testBit t then throw "DS write conflict"
  return {m with writes := m.writes ||| (1 <<< t), staged := m.staged.push (t,v)}

def consume (m : Memory) (addr : Nat) : Result (Memory × Vec) := do
  let t := addr/16
  unless addr%16 == 0 && t < 2048 && m.published.testBit t do throw "DS unpublished read"
  if m.writes.testBit t || m.reads.testBit t then throw "DS stale/duplicate read"
  let mask := 1 <<< t
  let v := m.lds[t]!
  unless v.size == 4 do throw "DS undefined"
  return ({m with reads := m.reads ||| mask},v)

def descriptor (a : Input) (w : Wave) (s : Nat) (direct : Bool) : Result (Nat × Nat) := do
  unless s+4 ≤ 128 && s%4 == 0 do throw "descriptor bank"
  let ptr ← w.getS s true
  let size ← w.getS (s+2)
  let ctrl ← w.getS (s+3)
  let mode := if direct then 0x4100 else if a.small then 0x4080 else 0
  unless ctrl == 0x20000 && ptr/2^48 == mode &&
      size == (if direct then a.k*128+16 else 2^31) do throw "descriptor mode"
  return (ptr%2^48,size)

-- A compact encoding of the actual eight halfwords. Decoding requires
-- an unbroken run of contiguous rounded dots or explicit numeric zeros.
def pack (v : Vec) : Result Packet := do
  unless v.size == 4 do throw "packet width"
  match v[0]! with
  | .pair (.num 0) (.num 0) =>
    unless v.all (· == .pair (.num 0) (.num 0)) do throw "mixed padding"
    return .zero
  | .pair (.half p n) _ =>
    for i in [:4] do
      unless v[i]! == .pair (.half (p+2*i) n) (.half (p+2*i+1) n) do throw "wrong pair"
    return .dots p n
  | _ => throw "unrounded output"

def commit (a : Input) (m : Memory) (addr : Nat) (v : Vec)
    (wave lane pc reg : Nat) : Result Memory := do
  let ptr := base 4
  unless addr%16 == 0 && ptr ≤ addr && addr+16 ≤ ptr+2*a.groups*a.shape.m*a.n do
    throw s!"store bounds {addr}"
  let p := (addr-ptr)/2
  if m.localOutput.testBit (p/8) then throw "overlapping local packet"
  let e := p/a.n/a.shape.m
  let r := p/a.n%a.shape.m
  let c := p%a.n
  let tile := (e,r/64,c/256)
  if m.tile.isSome && m.tile != some tile then throw "mixed tile"
  let j := 2*(r%64/16)+c%256/128
  let atPC := Store.branch j + (if j < 6 then 288 else 280) - (if a.small then 48 else 0)
  unless pc == atPC && reg == Store.start j &&
    (r%64,c%256) == dst wave (j/2) (j%2) lane 0 do throw "wrong output owner"
  let packet ← pack v
  return {m with localOutput := m.localOutput ||| (1 <<< (p/8)), outputLog := m.outputLog.push (p/8,packet),tile := some tile}

def operands (w : Wave) (reg : Nat) : Result (Array Vec) := do
  w.readV reg 4
  return #[w.v[reg]!,w.v[reg+1]!,w.v[reg+2]!,w.v[reg+3]!]

def memOp (a : Input) (w : Wave) (m : Memory) (i : Ins) (pc : Nat) :
    Result (Wave × Memory) := do
  if w.exec == 0 then return (w,m)
  let direct := i.kind == .directA
  let buf := direct || i.kind == .packedB
  let store := i.kind == .dsWrite || i.kind == .globalD
  let addr ← lanes w (256+i.a) 0 (i.kind == .globalA || i.kind == .globalD)
  let (ptr,extent) ← if buf then descriptor a w i.b direct else pure (0,0)
  let m0 ← if direct then w.getS 124 else pure 0
  let data ← if direct then pure #[] else operands w i.dst
  let mut m := m
  let mut vs := data
  for l in [:64] do
    if !w.exec.testBit l then continue
    let x := (← val addr[l]!)+i.lit
    if store then
      let src := #[data[0]![l]!,data[1]![l]!,data[2]![l]!,data[3]![l]!]
      if i.kind == .dsWrite then m ← publish m x src
      else m ← commit a m x src w.id l pc i.dst
    else
      let mut got := #[]
      if i.kind == .dsRead then
        let (next,vec) ← consume m x
        m := next
        got := vec
      else
        if buf && x+16 > extent then throw "buffer extent"
        got ← fetch a (i.kind == .packedB) (ptr+x)
      if direct then m ← publish m (m0+16*l) got
      else
        for k in [:4] do
          vs := vs.modify k fun old => old.set! l got[k]!
  let mut w := w
  if !store && !direct then
    for k in [:4] do w := w.writeV (i.dst+k) vs[k]!
  let dep := if direct then (1,0) else if store then (0,0) else (256+i.dst,4)
  if i.kind == .dsWrite || i.kind == .dsRead then w := {w with lg := dep::w.lg}
  else w := {w with vm := dep::w.vm}
  return (w,m)

end Hcu.Gfx
