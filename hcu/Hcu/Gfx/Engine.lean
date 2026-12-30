import Hcu.Gfx.Memory
import Hcu.Check.Epoch
import Hcu.Check.SmallDot

namespace Hcu.Gfx
open Hcu.Masked

def dispatch (a : Input) (w : Wave) (m : Memory) (i : Ins) : Result (Wave × Memory) := do
  let pc := w.pc
  let w := {w with pc := pc+i.size}
  match i.kind with
  | .mmac => return (← mmac a w i,{m with mmacs := m.mmacs+1})
  | .vector => return (← vector w i,m)
  | .globalA | .globalD | .directA | .packedB | .dsRead | .dsWrite => memOp a w m i (4*pc)
  | _ => return (← scalar a w i,m)

-- Barrier completion is a contract for outstanding DS writes only.
-- Direct-to-LDS transfers and all register destinations must be ready.
def arrived (w : Wave) : Bool :=
  w.exec == full && w.lg.all (· == (0,0)) && w.vm.all (· == (0,0))

def segment (a : Input) (code : Code) (start : Wave) (mem : Memory) :
    Result (Wave × Memory × Option Nat) := do
  let mut w := start
  let mut m := mem
  for _ in [:8192] do
    let pc := w.pc
    let some i := code[pc]? | throw "PC outside symbol"
    if i.kind == .barrier || i.kind == .halt then
      unless arrived w do throw s!"incomplete wave at {pc*4}, LG {w.lg}, VM {w.vm}"
      let event := if i.kind == .barrier then some (4*pc) else none
      return ({w with pc := pc+1,lg := []},m,event)
    match dispatch a w m i with
    | .error err => throw s!"pc={pc*4} {repr i} {err}"
    | .ok (next,mem') =>
      w := next
      m := mem'
  throw "wave fuel exhausted"

def footprint (slot : Nat) := if slot == 0 then 0 else ((1 <<< 1024)-1) <<< (1024*(slot-1))

def agreedPC (small : Bool) (depth g : Nat) :=
  if small then (if g == 0 then 0x570 else if g == depth then 0x1b0 else 0x92c)
  else (Epoch.phase depth g).1

def group (a : Input) (code : Code) (bid : Nat) (mem : Memory) : Result Memory := do
  let mut waves := (Array.range 4).map (init bid)
  let mut m := mem
  let mut tile := 0
  let mut g := 0
  let depth := a.shape.depth
  for _ in [:1+16*(depth+1)] do
    let mut stop := none
    let mut spans : List Order.Span := []
    for id in [:4] do
      let (w,next,hit) ← segment a code waves[id]! m
      if id != 0 && stop != hit then throw "divergent barrier"
      stop := hit
      m := next
      waves := waves.set! id w
      let read := if hit.isSome then footprint (Epoch.phase depth g).2.1 else 0
      unless m.localReads == read do throw s!"LDS reads phase {g}"
      spans := ⟨id,hit,m.localReads,m.localWrites,m.localOutput⟩ :: spans
      m := {m with localReads := 0,localWrites := 0,localOutput := 0}
    m := {m with rounds := ⟨bid,stop,spans.reverse⟩ :: m.rounds}
    let some pc := stop | do
      unless g == 0 && m.tile.isNone && m.writes == 0 && m.published == 0 do
        throw "incomplete tile at exit"
      return m
    unless pc == agreedPC a.small depth g && m.writes == footprint (Epoch.phase depth g).2.2 do
      throw s!"wrong generation wave barrier pc={pc} phase={g}"
    m := {m with published := m.writes,writes := 0,reads := 0,barriers := m.barriers+1}
    if g == depth then
      let some (e,r,c) := m.tile | throw "tile without output"
      m := {m with jobs := (e,r,c,bid,tile)::m.jobs,tile := none}
      tile := tile+1
      g := 0
    else
      if m.tile.isSome then throw "premature store"
      g := g+1
  throw "workgroup fuel exhausted"

def launch (words : List Nat) (a : Input) : Result Memory := do
  let code ← parse words.toArray
  let s := a.shape
  unless s.m > 0 && s.m ≤ 256 && (s.panels == 1 || s.panels == 2) &&
    s.depth > 0 && s.depth ≤ 32 && s.left ≤ s.m && s.right ≤ s.m &&
    s.grid > 0 && s.grid ≤ 128 do throw "unsupported launch"
  let mut mem : Memory := {machineStores := Array.replicate (2*s.m*a.n/8) .keep}
  for bid in [:s.grid] do
    match group a code bid mem with
    | .error err => throw s!"CTA {bid}: {err}"
    | .ok m => mem := m
  return {mem with jobs := mem.jobs.reverse,rounds := mem.rounds.reverse}

def observed (words : List Nat) (a : Input) : Result (List Grid.Tile × Nat × Nat) := do
  let m ← launch words a
  return (m.jobs,m.mmacs,m.barriers)

end Hcu.Gfx
