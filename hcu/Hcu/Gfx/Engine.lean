import Hcu.Sem.Parallel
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

abbrev Local := Wave × Memory
abbrev Stop := Wave × Memory × Option Nat

-- One instruction. Source registers, queue state, address calculation,
-- reads and writes all belong to the task being scheduled.
def instruction (a : Input) (code : Code) : Parallel.Op Local Stop := fun (w,m) => do
  let pc := w.pc
  let some i := code[pc]? | throw "PC outside symbol"
  if i.kind == .barrier || i.kind == .halt then
    unless arrived w do throw s!"incomplete wave at {pc*4}, LG {w.lg}, VM {w.vm}"
    let event := if i.kind == .barrier then some (4*pc) else none
    return .inr ({w with pc := pc+1,lg := []},m,event)
  match dispatch a w m i with
  | .error err => throw s!"pc={pc*4} {repr i} {err}"
  | .ok pair => return .inl pair

def footprint (slot : Nat) := if slot == 0 then 0 else ((1 <<< 1024)-1) <<< (1024*(slot-1))

def agreedPC (small : Bool) (depth g : Nat) :=
  if small then (if g == 0 then 0x570 else if g == depth then 0x1b0 else 0x92c)
  else (Epoch.phase depth g).1

structure Block where
  bid : Nat
  waves : Array Wave
  mem : Memory := {}
  tile : Nat := 0
  phase : Nat := 0

abbrev Waves := Nat → Nat → Parallel.Scheduler Local Stop
abbrev Blocks := Parallel.Scheduler Block Memory

-- One workgroup step runs the current generation until all four waves
-- stop. Their only shared read source is the last published snapshot.
-- Joining checks data races before publishing the next generation.
def generation (a : Input) (choose : Waves) : Parallel.Op Block Memory := fun state => do
  let bid := state.bid
  let mut m := state.mem
  let tile := state.tile
  let g := state.phase
  let depth := a.shape.depth
  let snapshot : Memory := {lds := m.lds, published := m.published}
  let tasks := state.waves.toList.map fun w => Parallel.Task.live 8192 (w,snapshot)
  let results := choose bid m.barriers tasks
  unless results.length == 4 do throw "wrong wave count"
  let mut stop := none
  let mut waves := #[]
  let mut spans : List Order.Span := []
  let mut lds := m.lds
  let mut written := 0
  let mut read := 0
  for result in results do
    let (w,part,hit) ← result
    let id := waves.size
    unless id == w.id && (id == 0 || stop == hit) do throw "divergent barrier"
    waves := waves.push w
    stop := hit
    let expected := if hit.isSome then footprint (Epoch.phase depth g).2.1 else 0
    unless part.reads == expected do throw s!"LDS reads phase {g}"
    unless (written &&& (part.writes ||| part.reads)) == 0 &&
        (read &&& part.writes) == 0 do throw "cross-wave LDS conflict"
    written := written ||| part.writes
    read := read ||| part.reads
    for (idx,v) in part.staged do lds := lds.set! idx v
    if let some tag := part.tile then
      if m.tile.isSome && m.tile != some tag then throw "mixed workgroup tile"
      m := {m with tile := some tag}
    m := {m with outputLog := m.outputLog ++ part.outputLog, mmacs := m.mmacs+part.mmacs}
    spans := ⟨id,hit,part.reads,part.writes,part.localOutput⟩ :: spans
  m := {m with rounds := ⟨bid,stop,spans.reverse⟩ :: m.rounds}
  let some pc := stop | do
    unless g == 0 && m.tile.isNone && written == 0 && m.published == 0 do
      throw "incomplete tile at exit"
    return .inr m
  unless pc == agreedPC a.small depth g && written == footprint (Epoch.phase depth g).2.2 do
    throw s!"wrong generation wave barrier pc={pc} phase={g}"
  m := {m with lds, published := written,barriers := m.barriers+1}
  if g == depth then
    let some (e,r,c) := m.tile | throw "tile without output"
    m := {m with jobs := (e,r,c,bid,tile)::m.jobs,tile := none}
    return .inl ⟨bid,waves,m,tile+1,0⟩
  if m.tile.isSome then throw "premature store"
  return .inl ⟨bid,waves,m,tile,g+1⟩

def grid (a : Input) (choose : Blocks) : Result Memory := do
  let s := a.shape
  unless s.m > 0 && s.m ≤ 256 && (s.panels == 1 || s.panels == 2 || s.panels == 16) &&
    s.depth > 0 && s.depth ≤ 32 && s.left ≤ s.m && s.right ≤ s.m &&
    s.grid > 0 && s.grid ≤ 128 do throw "unsupported launch"
  let tasks := (List.range s.grid).map fun bid =>
    Parallel.Task.live (1+16*(s.depth+1)) ({bid,waves := (Array.range 4).map (init bid)} : Block)
  let mut m : Memory := {}
  let mut dst : Array Packet := Array.replicate (a.groups*s.m*a.n/8) .keep
  let mut bid := 0
  for result in choose tasks do
    match result with
    | .error err => throw s!"CTA {bid}: {err}"
    | .ok b =>
      for (idx,packet) in b.outputLog do
        unless dst[idx]? == some .keep do throw "overlapping packet"
        dst := dst.set! idx packet
      m := {m with jobs := b.jobs ++ m.jobs, rounds := b.rounds ++ m.rounds,
                   mmacs := m.mmacs+b.mmacs, barriers := m.barriers+b.barriers}
      bid := bid+1
  return {m with machineStores := dst,jobs := m.jobs.reverse,rounds := m.rounds.reverse}

def defaultWaves (a : Input) (code : Code) : Waves :=
  fun _ _ => List.map (Parallel.value (instruction a code))

def defaultBlocks (a : Input) (waves : Waves) : Blocks :=
  List.map (Parallel.value (generation a waves))

def launch (words : List Nat) (a : Input) : Result Memory := do
  let code ← parse words.toArray
  grid a (defaultBlocks a (defaultWaves a code))

def Legal (a : Input) (code : Code) (waves : Waves) (blocks : Blocks) :=
  (∀ bid epoch, Parallel.Legal (instruction a code) (waves bid epoch)) ∧
  Parallel.Legal (generation a waves) blocks

theorem legalDefault (a : Input) (code : Code) :
    Legal a code (defaultWaves a code) (defaultBlocks a (defaultWaves a code)) :=
  ⟨fun _ _ => Parallel.serial _,Parallel.serial _⟩

theorem independent {a code waves blocks} (legal : Legal a code waves blocks) :
    grid a blocks = grid a (defaultBlocks a (defaultWaves a code)) := by
  have hw : waves = defaultWaves a code := by
    funext bid epoch
    exact Parallel.deterministic _ (legal.1 bid epoch)
  subst waves
  rw [Parallel.deterministic _ legal.2]
  rfl

def scheduled (ws : List Nat) (a : Input) (m : Memory) :=
  ∃ code, parse ws.toArray = .ok code ∧
    ∀ waves blocks, Legal a code waves blocks → grid a blocks = .ok m

theorem allSchedules {ws a m} (done : launch ws a = .ok m) : scheduled ws a m := by
  cases e : parse ws.toArray with
  | error => simp [launch,e,bind,Except.bind] at done
  | ok code =>
    refine ⟨code,e,?_⟩
    intro waves blocks ok
    rw [independent ok]
    simpa [launch,e,bind,Except.bind] using done

def observed (words : List Nat) (a : Input) : Result (List Grid.Tile × Nat × Nat) := do
  let m ← launch words a
  return (m.jobs,m.mmacs,m.barriers)

end Hcu.Gfx
