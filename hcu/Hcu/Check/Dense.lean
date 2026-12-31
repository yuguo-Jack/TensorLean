import Hcu.Check.Synchrony
import Hcu.Sem.Rendezvous
import Hcu.Gfx.State

namespace Hcu.Attention.Dense
open Hcu.Gfx

-- A projection keeps every SOPP edge, MMAC and barrier. Only the scalar
-- definitions required by the selected conditions need numeric semantics.
-- Other conditions are nondeterministic, including at repeated visits.
inductive Action
  | stop
  | sync
  | ready
  | matrix
  | store (address data offset : Nat)
  | go (j : Nat)
  | fork (j : Nat)
  | test (mode j : Nat)
  | arg (dst width offset : Nat)
  | alu (op d x y : Nat)
  deriving Inhabited, Repr

structure Row where
  pc : Nat
  action : Action
  deriving Inhabited, Repr

abbrev Program := Array Row
-- Event = (static instruction ordinal, true for MMAC and false for barrier)
abbrev Event := Nat × Bool
structure State where
  ip : Nat
  wave : Wave
  log : List Event := []
  writes : List Nat := []

def initial (group : Nat) : State :=
  ⟨0, {id := 0, s := (((Array.replicate 128 U).set! 6 group).set! 126 (U-1)).set! 127 (U-1), v := #[]}, [], []⟩

-- Dense, non-varlen, Lq=Lk=128. The null fields are two dwords each.
-- No default value is available for unknown ABI words.
def param : Nat → Nat
  | 0xb4 | 0xb8 => 128
  | 0x228 | 0x138 | 0x13c | 0x148 | 0x14c | 0x158 | 0x15c => 0
  | _ => U

def argument (w : Wave) (d n offset : Nat) : Result Wave := do
  unless offset != 0 && d+n ≤ 128 do throw "indirect argument"
  let mut s := w.s
  for k in [:n] do
    s := s.set! (d+k) (param (offset+4*k))
  return { w with s, lg := (d,n)::w.lg }

-- The destination flag is kept only for instructions defining a live SCC.
-- An unmodelled SCC is invalidated so a later use fails closed.
def alu (w : Wave) (op d a b : Nat) : Result Wave := do
  let wide := [2,4,5,8,15,21].contains op
  if op == 3 || op == 15 then
    let some yes := w.scc | throw "undefined select"
    return ← w.putS d (← w.getS (if yes then a else b) wide) wide
  let x ← w.getS a wide
  let y ← if op == 1 || op == 2 then pure 0 else if op == 14 then pure b else w.getS b wide
  let flag := fun t => {w with scc := some t}
  let kill := {w with scc := none}
  match op with
  | 1 | 2 => w.putS d x wide
  | 4 => return flag (x == y)
  | 5 => return flag (x != y)
  | 6 => kill.putS d (x+y)
  | 7 => kill.putS d (x+U-y)
  | 8 => (flag (x &&& y != 0)).putS d (x &&& y) true
  | 9 => kill.putS d (x <<< (y%32))
  | 10 => kill.putS d (x >>> (y%32))
  | 11 => kill.putS d (bits (sign x >>> (y%32)))
  | 12 => return flag (decide (sign x ≤ sign y))
  | 13 | 14 => return flag (decide (sign x > sign y))
  | 16 => return flag (x == y)
  | 17 => return flag (x != y)
  | 18 => return flag (decide (sign x ≥ sign y))
  | 19 => return flag (decide (sign x < sign y))
  | 20 => return flag (x.testBit (y%32))
  | 21 => (flag (x ^^^ y != 0)).putS d (x ^^^ y) true
  | _ => throw "unknown scalar operation"

def condition (w : Wave) (mode : Nat) : Result Bool := do
  if mode == 6 then return (← w.getS 106 true) == 0
  let some yes := w.scc | throw "undefined condition"
  match mode with
  | 4 => return !yes
  | 5 => return yes
  | _ => throw "unknown condition"

inductive Outcome
  | stop
  | step (s : State)
  | fork (a b : State)

def next (p : Program) (s : State) : Result Outcome := do
  let some r := p[s.ip]? | throw "bad pc"
  let t := {s with ip := s.ip + 1}
  match r.action with
  | .stop =>
    unless s.wave.lg.isEmpty do throw "pending arguments"
    return .stop
  | .ready => return .step {t with wave := {s.wave with lg := []}}
  | .sync => return .step {t with log := (r.pc,false)::s.log}
  | .store _ _ _ => return .step {t with writes := r.pc :: s.writes}
  | .matrix => return .step {t with log := (r.pc,true)::s.log}
  | .go j => return .step {s with ip := j}
  | .fork j => return .fork t {s with ip := j}
  | .test mode j => return .step (if ← condition s.wave mode then {s with ip := j} else t)
  | .arg d n off => return .step {t with wave := ← argument s.wave d n off}
  | .alu op d a b => return .step {t with wave := ← alu s.wave op d a b}

def run (p : Program) (choices : Nat → Bool) : Nat → State → Option (List Event × List Nat)
  | 0, _ => none
  | k+1, s =>
    match next p s with
    | .error _ => none
    | .ok .stop => some (s.log.reverse, s.writes.reverse)
    | .ok (.step t) => run p choices k t
    | .ok (.fork a b) => run p choices k (if choices k then b else a)

def check (p : Program) (expected : List Event) (outputs : List (List Nat)) : Nat → State → Bool
  | 0, _ => false
  | k+1, s =>
    match next p s with
    | .error _ => false
    | .ok .stop => s.log.reverse == expected && outputs.contains s.writes.reverse
    | .ok (.step t) => check p expected outputs k t
    | .ok (.fork a b) => check p expected outputs k a && check p expected outputs k b

def Satisfies (tr : List Event) (allowed : List (List Nat))
    (out : Option (List Event × List Nat)) :=
  ∃ stores ∈ allowed, out = some (tr,stores)

theorem total {p tr allowed k s} (h : check p tr allowed k s = true) :
    ∀ choices, Satisfies tr allowed (run p choices k s) := by
  induction k generalizing s with
  | zero => contradiction
  | succ k ih =>
    intro choices
    rw [check] at h
    rw [run]
    cases e : next p s with
    | error msg => simp [e] at h
    | ok o =>
      cases o with
      | stop =>
        simp only [e,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
        exact ⟨_,h.2,by rw [h.1]⟩
      | step t => exact ih (by simpa [e] using h) choices
      | fork a b =>
        simp only [e,Bool.and_eq_true] at h
        change Satisfies tr allowed (run p choices k (if choices k then b else a))
        split
        · exact ih h.2 choices
        · exact ih h.1 choices

def Total (p : Program) (group k : Nat) (tr : List Event) (allowed : List (List Nat)) :=
  ∀ choices, Satisfies tr allowed (run p choices k (initial group))

-- Each wave chooses independently. Its extracted trace contains every
-- barrier and MMAC. Other local work is erased before scheduling.
def GroupTotal (p : Program) (group k : Nat) (tr : List Event) (allowed : List (List Nat)) :=
  Total p group k tr allowed ∧ ∀ choices : List (Nat → Bool),
    Rendezvous.Safe (choices.map (fun f => ((run p f k (initial group)).map Prod.fst).getD []))

theorem groupTotal {p group k tr allowed} (h : check p tr allowed k (initial group) = true) :
    GroupTotal p group k tr allowed := by
  refine ⟨total h,?_⟩
  intro choices
  apply Rendezvous.safe
  refine ⟨Rendezvous.barriers tr,?_⟩
  intro w hw
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨_,_,ok⟩ := total h f
  rw [ok]
  rfl

-- Validate the sparse projection against the full instruction words.
-- Live SGPRs are checked separately by protectedFlow. Control transfers,
-- barriers, MMACs and store sites may never be elided.
def encoding (op d a b : Nat) : Option Nat := do
  guard (a < 255 && b < 255 && d < 128)
  if op == 1 || op == 2 then
    guard (b == 0)
    return 0xbe800000 + 65536*d + (op-1)*256 + a
  if op == 14 then
    guard (d == 0 && a < 128)
    return 0xb2000000 + a*65536 + b
  let tags := #[0,0,0,0x8500,0xbf12,0xbf13,0x8100,0x8180,0x8680,
    0x8e00,0x8f00,0x9000,0xbf05,0xbf02,0,0x8580,0xbf06,0xbf07,0xbf03,0xbf04,0xbf0d,0x8880]
  let tag ← tags[op]?
  guard (tag != 0 && (tag < 0xbf00 || d == 0))
  return (tag+d)*65536 + a + 256*b

def landing (p : Program) (target j : Nat) : Bool :=
  match p[j]? with
  | none => false
  | some toRow => target ≤ toRow.pc && (j == 0 || p[j-1]!.pc < target)

def matchesRow (p : Program) (word : Nat) (node : Sync.Node) (r : Row) : Bool :=
  match r.action, node with
  | .stop, .halt => true
  | .ready, .edge _ _ => word == 0xbf8cc07f
  | .sync, .barrier _ => true
  | .store a v d, .edge _ _ =>
      a < 255 && v < 256 && d < 4096 &&
        word == Raw.two (0xdc708000+d) (0x7f0000+v*256+a)
  | .matrix, .edge _ _ => Raw.matrix (word % Raw.radix)
  | .go j, .edge _ b => word / 65536 == 0xbf82 && landing p b j
  | .fork j, .edge _ b =>
      Raw.branch word && word / 65536 != 0xbf82 && landing p b j
  | .test m j, .edge _ b =>
      [4,5,6].contains m && word / 65536 == 0xbf80 + m && landing p b j
  | .arg d n off, .edge _ _ =>
      let h := if n == 1 then 0xc002 else if n == 2 then 0xc006 else 0xc00a
      [1,2,4].contains n && d+n ≤ 128 && off < Raw.radix &&
        word == Raw.two (h*65536+d*64+2) off
  | .alu op d x y, .edge _ _ => encoding op d x y == some word
  | _, _ => false

def linked (c : Raw.Code) (p : Program) : Bool := Id.run do
  let some g := Sync.graph c | return false
  let mut j := 0
  for i in [:c.size] do
    let w := Raw.fst c i
    if j < p.size && p[j]!.pc == i then
      if !matchesRow p c[i]! g[i]! p[j]! then return false
      j := j+1
    else if Raw.branch w || Raw.matrix w || w/65536 == 0xdc70 || w == 0xbf8a0000 || w == 0xbf810000 then
      return false
  return j == p.size

-- Bits 0..127 represent individual SGPRs, including VCC and EXEC.
-- Bit 128 denotes SCC. For unretained operations we only need an
-- overapproximation of their scalar writes. Reject unknown encodings.
def regs (d n : Nat) := ((1 <<< n)-1) <<< d
def scc := 1 <<< 128
def source (i n : Nat) := if i < 128 then regs i n else 0

def effects (a : Action) : Nat × Nat := -- (reads, writes)
  match a with
  | .arg d n off => (if off == 0 then 0 else regs 4 2, regs d n)
  | .test mode _ => (if mode == 6 then regs 106 2 else scc, 0)
  | .alu op d x y =>
    let width := if [2,4,5,8,15,21].contains op then 2 else 1
    let select := op == 3 || op == 15
    let mov := op == 1 || op == 2
    let left := source x width
    let right := if mov || op == 14 then 0 else source y width
    let use := left ||| right ||| (if select then scc else 0)
    let wr := if [4,5,12,13,14,16,17,18,19,20].contains op then scc
              else regs d width ||| (if select || mov then 0 else scc)
    (use,wr)
  | _ => (0,0)

def clobber (w : Nat) : Option Nat := do
  let hi := w/65536
  let d := hi%128
  let tag := hi-d
  if hi == 0xbf80 || hi == 0xbf8c then return 0
  if tag == 0xbf00 || tag == 0xb200 then return scc
  if tag == 0xbe80 then
    match w/256%256 with
    | 0 | 8 => return regs d 1
    | 1 => return regs d 2
    | 32 => return regs d 2 ||| regs 126 2 ||| scc
    | 48 => return regs d 1 ||| scc
    | _ => none
  else if [0xc002,0xc006,0xc00a,0xc00e,0xc012].contains hi then
    return regs (w/64%128) (1 <<< (hi/4%8))
  else if [0x8500,0x8580,0x9200,0x9600].contains tag then
    return regs d (if tag == 0x8580 then 2 else 1)
  else if [0x8000,0x8080,0x8100,0x8180,0x8200,0x8280,0x8600,0x8680,0x8780,0x8800,
           0x8880,0x8900,0x8e00,0x8e80,0x8f00,0x8f80,0x9000,0x9080,0x9280].contains tag then
    let wide := [0x8680,0x8780,0x8880,0x8e80,0x8f80,0x9080].contains tag
    return regs d (if wide then 2 else 1) ||| scc
  else if [0xd04a,0xd0c4].contains hi then return regs (w%256) 2
  else if hi == 0xd1e8 then return regs (w/256%128) 2
  else if [0x19,0x1c,0x3e].contains (w/2^25) then return regs 106 2
  else if w/2^25 == 0x3f then
    let op := w/512%256
    if op == 2 then return regs (w/2^17%256) 1
    guard ([1,6,7,32,33,34,35,44,56,83].contains op)
    return 0
  else
    guard ([0,1,2,5,11,16,17,18,19,20,21,52,59].contains (w/2^25) ||
      [0xd100,0xd105,0xd1c8,0xd1cb,0xd1d3,0xd1fd,0xd1fe,0xd213,0xd285,0xd288,
       0xd28c,0xd28d,0xd28f,0xd393,0xd394,0xd395,0xd87e,0xd9f0,0xd9fe,0xdc48,
       0xdc50,0xdc5c,0xdc70,0xe055,0xe05d,0xffd4].contains hi)
    return 0

-- Check the live-out sets over every CFG edge, including backedges.
-- At a skipped instruction no scalar needed by any successor may change.
def protectedFlow (c : Raw.Code) (p : Program) (live : Array Nat) : Bool := Id.run do
  if !linked c p || live.size != c.size then return false
  let some g := Sync.graph c | return false
  let mut j := 0
  for i in [:c.size] do
    let out := match g[i]! with
      | .halt => 0
      | .barrier a => live[a]!
      | .edge a b => live[a]! ||| live[b]!
    if j < p.size && p[j]!.pc == i then
      let (use,wr) := effects p[j]!.action
      if use &&& live[i]! != use || (live[i]! ||| wr) &&& out != out then return false
      j := j+1
    else
      let some mask := clobber (Raw.fst c i) | return false
      if mask &&& out != 0 || live[i]! &&& out != out then return false
  return true

end Hcu.Attention.Dense
