import Std

/-!
A basic-block decoder for the two-wave LDS kernel. Each non-branch slice
has an exact operand form (including both words of every wide operation).
Only whole-wave predicates occur. false = producer, true = consumer.
Unknown slices and branches into the middle of a slice have no transition.
-/
namespace Hcu.PingPong

inductive Op where
  | init | load | vm | write | readPrev | lgkm | storePrev
  | inc | both | barrier | post | lastWait | readLast | storeLast | header | halt
  deriving DecidableEq, Repr

-- Signed SOPP displacement, in dwords relative to the following instruction.
def branch (ws : List Nat) (pc tag : Nat) (take : Bool) : Option Nat := do
  let w ← ws[pc/4]?
  guard (w / 65536 == tag)
  let after := pc + 4
  let imm := w % 65536
  if !take then return after
  if imm < 32768 then return after + 4*imm
  guard (4*(65536-imm) ≤ after)
  return after - 4*(65536-imm)

def slice (ws : List Nat) (pc : Nat) (data : List Nat) : Bool :=
  (ws.drop (pc/4)).take data.length == data

structure Wave where
  pc : Nat
  exec : Bool := true
  saved : Bool := false
  deriving Repr

-- Each path is cut at the loop header and at termination. The only
-- externally supplied tests are the uniform role and scalar comparisons.
def path (ws : List Nat) (consumer zero first last : Bool) :
    Nat → Wave → Option (List Op)
  | 0, _ => none
  | fuel+1, s => do
    match s.pc with
    | 0 =>
      guard (slice ws 0 [0xc00a0202,0,0xc0020182,16,0x68020081,0x260202bf,
        0x260600bf,0xbe840080,0xbf8cc07f,0xbf068006,0x7d9200bf,0x24080282])
      let pc ← branch ws 0x30 0xbf85 zero
      return .init :: (← path ws consumer zero first last fuel {s with pc})
    | 0x34 =>
      guard (slice ws 0x34 [0x7e040280,0x240a0682,0x7e020303])
      let pc ← branch ws 0x40 0xbf82 true
      guard (pc == 0x64 && s.exec)
      return [.header]
    | 0x64 =>
      guard (slice ws 0x64 [0xbe80206a,0x8882007e])
      let active := s.exec && consumer
      let pc ← branch ws 0x6c 0xbf88 (!active)
      path ws consumer zero first last fuel ⟨pc, active, active != s.exec⟩
    | 0x70 =>
      guard (slice ws 0x70 [0xbf068004])
      let pc ← branch ws 0x74 0xbf85 first
      path ws consumer zero first last fuel {s with pc}
    | 0x78 =>
      guard (s.exec && slice ws 0x78 [0x8100c104,0x86008100,0xd2000006,0x04111000,
        0xd86c0000,0x08000006,0x6c0c02c0,0x7e0e0302,0xd28f0006,0x00020c82,
        0x7e12020b,0xd1190006,0x00020c0a,0xd11c0007,0x00020f09,0xbf8cc07f,
        0xdc708000,0x007f0806])
      return [.readPrev,.lgkm,.storePrev] ++
        (← path ws consumer zero first last fuel {s with pc := 0xc0})
    | 0xc0 =>
      guard (slice ws 0xc0 [0xbe822302])
      let active := s.saved && !s.exec
      let pc ← branch ws 0xc4 0xbf88 (!active)
      path ws consumer zero first last fuel ⟨pc,active,s.exec⟩
    | 0xc8 =>
      guard (s.exec && slice ws 0xc8 [0xd28f0006,0x00020282,0x7e100209,
        0xd1190006,0x00020c08,0xd11c0007,0x00020f08,0xdc508000,0x067f0006,
        0x86008104,0xd2000007,0x04151000,0xbf8c0f70,0xd81a0000,0x00000607])
      let pc ← branch ws 0x104 0xbf82 true
      return [.load,.vm,.write] ++ (← path ws consumer zero first last fuel {s with pc})
    | 0x44 =>
      guard ((s.exec || s.saved) && slice ws 0x44 [0x87fe027e,0x81048104,
        0xbf060406,0x680202c0,0xbf8c0070,0xbf8a0000,0xbf8cc07f])
      let pc ← branch ws 0x60 0xbf85 last
      if pc == 0x64 then return [.inc,.both,.barrier,.post,.header]
      guard (pc == 0x108)
      return [.inc,.both,.barrier,.post] ++
        (← path ws consumer zero first last fuel {pc})
    | 0x108 =>
      guard (slice ws 0x108 [0xbf078006,0x7d9200bf,0x858080c1,0x8680006a,0xbe822000])
      let active := s.exec && consumer && !zero
      let pc ← branch ws 0x11c 0xbf88 (!active)
      path ws consumer zero first last fuel ⟨pc,active,s.exec⟩
    | 0x120 =>
      guard (s.exec && slice ws 0x120 [0x8106c106,0x86008106,0xd2000000,0x04111000,
        0xd86c0000,0x02000000,0xd2000000,0x040d0c06,0x7e020280,0xd28f0000,
        0x00020082,0x7e06020b,0x3200000a,0x38020303,0xbf8cc07f,0xdc708000,
        0x007f0200])
      return [.readLast,.lastWait,.storeLast] ++
        (← path ws consumer zero first last fuel {s with pc := 0x164})
    | 0x164 =>
      guard (ws.length == 90 && slice ws 0x164 [0xbf810000])
      return [.halt]
    | _ => none

def entry (ws : List Nat) (consumer zero : Bool) :=
  path ws consumer zero true false 10 {pc := 0}

def body (ws : List Nat) (consumer first last : Bool) :=
  path ws consumer false first last 10 {pc := 0x64}

def expected (consumer first last : Bool) : List Op :=
  let before := if consumer then
      (if first then [] else [Op.readPrev,.lgkm,.storePrev])
    else [.load,.vm,.write]
  let after := if last then
      (if consumer then [Op.readLast,.lastWait,.storeLast,.halt] else [.halt])
    else [.header]
  before ++ [.inc,.both,.barrier,.post] ++ after

abbrev Paths (ws : List Nat) : Prop :=
  (∀ c z : Bool, entry ws c z = some [.init, if z then .halt else .header]) ∧
  ∀ c f l : Bool, body ws c f l = some (expected c f l)

end Hcu.PingPong
