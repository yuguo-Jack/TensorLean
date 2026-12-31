import Hcu.Check.Port
import Hcu.Sem.Rendezvous

namespace Hcu.Contiguous
open Attention

-- Fast path of the public W16A16 256x256x64 assembly kernel. The cut
-- starts at PC index 474, after argument setup. A full tile has unit
-- alpha, zero beta, M and N multiples of 256 and K = 64 * depth > 0.
-- This is a control and MMAC operand projection, not a memory model.
-- A memory issue/drain is indexed by preceding barrier count and PC.
-- This log is produced by the branch interpreter, including loop backs.
abbrev LdsPoint := Nat × Nat

def writeRound (g : Nat) : List LdsPoint :=
  ((List.range 8).map fun a => (2*g,482+2*a)) ++ [(2*g+1,511)]

def readRound (w g h : Nat) : List LdsPoint :=
  let first := 702 + 363*(w/4) + 181*(g%2)
  let phase := 2*g+2+h
  ((List.range 16).map fun a =>
    (phase,first + 84*h + a + (if h = 1 ∧ a ≥ 8 then 4 else 0))) ++
    [(phase,first+16+93*h)]

def points (w n : Nat) : List LdsPoint :=
  if w < 8 then (List.range n).flatMap (fun g => (List.range 2).flatMap (readRound w g))
  else (List.range n).flatMap writeRound

structure Trace where
  barriers : Array Nat := #[]
  feeds : Nat := 0
  macs : Nat := 0
  stores : Nat := 0
  zeros : Nat := 0
  stop : Nat := 0
  lds : Array LdsPoint := #[]
  inputs : Array Nat := #[]
  changes : Array Port.Update := #[]
  deriving Repr, DecidableEq, Inhabited

def producer (n : Nat) : Trace :=
  ⟨((List.replicate n [497,512]).flatten ++ [516]).toArray,8*n,0,0,0,517,(points 8 n).toArray,#[],#[]⟩

def pair (w i : Nat) : List Nat :=
  if w < 4 then if i%2 == 0 then [785,878] else [966,1059]
  else if i%2 == 0 then [1082,1175] else [1263,1356]

def consumer (w n : Nat) : Trace :=
  ⟨([689,691] ++ (List.range n).flatMap (pair w) ++ [1446,1496,1504,1538]).toArray,
    0,128*n,128,128,2633,(points w n).toArray,Port.stream n,Port.updates w n⟩

def expected (w n : Nat) := if w < 8 then consumer w n else producer n

-- Thirty-two destinations, four k16 visits per K tile. Register pairs
-- for B alternate between the two banks on successive iterations.
def mac (j : Nat) :=
  let d := 4*(j%32)
  let a := 128 + 4*(j%16) + 2*(j/32%2)
  let b := 192 + 16*(j/128%2) + 8*(j/16%2) + 2*(j/32%4)
  Raw.two (0xffd40000+d) (Raw.triplet a b d)

def layout (c : Raw.Code) : Array Nat := Id.run do
  let mut a := #[0]
  for w in c do a := a.push (a.back! + if w < Raw.radix then 1 else 2)
  return a

-- Verify signed SOPP targets in DWORDs, including branches not taken
-- on the interior path. Out-of-scope paths fail at the next iteration.
def jump (pc : Nat) : Option (Nat × Nat) :=
  match pc with
  | 477 | 479 => some (0xbf85,518)
  | 510 => some (0xbf85,513)
  | 514 => some (0xbf85,481)
  | 519 => some (0xbf85,521)
  | 679 => some (0xbf84,685)
  | 698 | 882 | 1245 => some (0xbf85,1427)
  | 701 => some (0xbf85,1065)
  | 1063 => some (0xbf84,702)
  | 1064 => some (0xbf82,1427)
  | 1426 => some (0xbf84,1065)
  | 1428 | 1430 | 1445 => some (0xbf84,2634)
  | 1436 | 1442 => some (0xbf85,2634)
  | 2632 => some (0xbf82,2633)
  | _ => none

def shape (c : Raw.Code) : Bool := Id.run do
  if c.size != 2634 then return false
  let offsets := layout c
  for pc in [474:c.size] do
    let word := Raw.fst c pc
    if let some (op,target) := jump pc then
      if c[pc]! >= Raw.radix || word/65536 != op ||
          Gfx.target offsets[pc]! (word%65536) != some offsets[target]! then return false
    else if Raw.branch word then return false
  -- The s23, s73 and s81 definitions and SCC producers are part of
  -- this fixed slice. Stop at the indirect transfer if K has no tile.
  let required : List (Nat × Nat) := [
    (7,0x7fec0300),(144,0x2101ec86),(145,0x7e920580),
    (474,0x8f058617),(476,0xbf068005),(478,0xbf058749),(480,0xbed10080),
    (498,0x80518151),(509,0xbf048151),(511,0xbf8c0f70),(513,0xbf040551),
    (515,0xbf8c0f70),(518,0xbf058749),(678,0xbf068005),(690,0xbf8c0f70),
    (697,0xbf0b8005),(699,0x86464987),(700,0xbf098446),
    (880,0x80858105),(881,0xbf008005),(1061,0x80858105),(1062,0xbf008005),
    (1243,0x80858105),(1244,0xbf008005),(1424,0x80858105),(1425,0xbf008005),
    (1427,0xb4290000),(1429,0xbf06f228),(1431,Raw.two 0x864414ff 255),
    (1432,0x804609c1),(1433,0xbf094602),(1434,0x85448044),(1435,0xb5440000),
    (1437,Raw.two 0x864415ff 255),(1438,0x80460ac1),(1439,0xbf094603),
    (1440,0x85448044),(1441,0xb5440000),(1443,0x864517bf),(1444,0xbf068045)]
  return (required.all fun (pc,w) => c[pc]? == some w) &&
    ([718,811,899,992,1081,1174,1262,1355].all fun pc => c[pc]? == some 0xbf8cc07f) &&
    ([879,1060,1242,1423,1503].all fun pc => c[pc]? == some 0xbf8c0f70)

def play (c : Raw.Code) (w n : Nat) : Except Nat Trace := do
  let mut pc := 474
  let mut remain := n
  let mut issued := 0
  let mut log : Trace := {}
  for _ in [:2200+400*n] do
    let some row := c[pc]? | throw pc
    let word := row % Raw.radix
    if row == 0xbf810000 then return {log with stop := pc}
    if pc == 684 then throw pc
    if let some (_,dst) := jump pc then
      let take := match pc with
        | 477 | 698 | 882 | 1245 => remain == 0
        | 479 | 519 => decide (w ≤ 7)
        | 510 => decide (issued < 1)
        | 514 => decide (issued < remain)
        | 679 | 1063 | 1426 => remain != 0
        | 701 => decide (w%8 ≥ 4)
        | 1064 | 2632 => true
        | _ => false
      pc := if take then dst else pc+1
      continue
    if pc == 498 then issued := issued+1
    if [880,1061,1243,1424].contains pc then
      if remain == 0 then throw pc
      remain := remain-1
    if 685 ≤ pc && pc < 1427 then
      if !Port.scalarOnly row then
        log := {log with inputs := log.inputs.push row}
      else if Port.touchesB row then
        log := {log with changes := log.changes.push (log.inputs.size,pc,row)}
    if pc < 1447 && (word == 0xe05d1000 || (pc == 511 && row == 0xbf8c0f70) ||
        word/65536 == 0xd9fe || row == 0xbf8cc07f) then
      log := {log with lds := log.lds.push (log.barriers.size,pc)}
    if row == 0xbf8a0000 then log := {log with barriers := log.barriers.push pc}
    if word == 0xe05d1000 then
      unless row == Raw.two word (0x800b00e0+log.feeds%8) do throw pc
      log := {log with feeds := log.feeds+1}
    if 550 ≤ pc && pc < 678 then
      unless row == 0x7e000280 + 131072*log.zeros do throw pc
      log := {log with zeros := log.zeros+1}
    if Raw.matrix word then
      unless row == mac log.macs do throw pc
      log := {log with macs := log.macs+1}
    if word == 0xe0681000 then
      unless row == Raw.two word (0x80030086 + 256*log.stores + log.stores%4) do throw pc
      log := {log with stores := log.stores+1}
    pc := pc+1
  throw pc

def accepted (c : Raw.Code) (n : Nat) :=
  shape c && (0 < n && n ≤ 64) && (List.range 12).all fun w =>
    decide ((play c w n).toOption = some (expected w n))

end Hcu.Contiguous

namespace Hcu.Contiguous

theorem counts (w n : Nat) :
    (expected w n).barriers.size = if w < 8 then 2*n+6 else 2*n+1 := by
  have pro (k : Nat) : (List.replicate k [497,512]).flatten.length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]; omega
  have con (k : Nat) : ((List.range k).flatMap (pair w)).length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq : (pair w k).length = 2 := by unfold pair; split <;> split <;> rfl
      simp [List.range_succ,ih,eq]
      omega
  unfold expected
  split <;> simp [producer,consumer,pro,con] <;> omega

-- Map each static stop to work followed by a rendezvous at its dynamic
-- ordinal. This is a two-stage model. It assumes distinct barrier PCs
-- can meet by ordinal and retired waves no longer participate.
def phases (start : Nat) : List Nat → Rendezvous.Trace
  | [] => []
  | pc::xs => (pc,true)::(start,false)::phases (start+1) xs

theorem ordinals (xs : List Nat) (k : Nat) :
    Rendezvous.barriers (phases k xs) = List.range' k xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [phases,Rendezvous.barriers,List.range',ih]

def teamwork (c : Attention.Raw.Code) (n w : Nat) :=
  ((play c w n).toOption.getD {}).barriers.toList

def stage (waves base : Nat) (xs : Nat → List Nat) :=
  (List.range waves).map fun w => phases base (xs w)

theorem progress {waves base k : Nat} {xs : Nat → List Nat}
    (len : ∀ w, w < waves → (xs w).length = k) :
    Rendezvous.Safe (stage waves base xs) := by
  apply Rendezvous.safe
  refine ⟨List.range' base k,?_⟩
  intro tr ht
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp ht
  rw [ordinals,len w (List.mem_range.mp mem)]

def Checked (c : Attention.Raw.Code) (n : Nat) :=
  shape c = true ∧ 0 < n ∧ n ≤ 64 ∧
  (∀ w, w < 12 → (play c w n).toOption = some (expected w n)) ∧
  (∀ w, w < 12 → (teamwork c n w).length = if w < 8 then 2*n+6 else 2*n+1) ∧
  Rendezvous.Safe (stage 12 0 (fun w => (teamwork c n w).take (2*n+1))) ∧
  Rendezvous.Safe (stage 8 (2*n+1) (fun w => (teamwork c n w).drop (2*n+1)))

theorem certify {c n} (ok : accepted c n = true) : Checked c n := by
  simp only [accepted,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have len (w : Nat) (hw : w < 12) : (teamwork c n w).length =
      if w < 8 then 2*n+6 else 2*n+1 := by
    simp [teamwork,ok.2 w hw,counts]
  refine ⟨ok.1.1,ok.1.2.1,ok.1.2.2,ok.2,len,progress (k := 2*n+1) ?_,progress (k := 5) ?_⟩
  · intro w h
    simp only [List.length_take,len w h]
    split <;> omega
  intro w h
  simp [len w (by omega),h]

end Hcu.Contiguous
