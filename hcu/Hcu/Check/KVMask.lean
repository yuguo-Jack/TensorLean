import Hcu.Check.LogitPath

namespace Hcu.Attention.KVMask
open Raw LogitPath
open DeltaUse (Slot)

-- The slice begins at a scalar uniform branch and ends before the
-- gain broadcast. Keep distinct symbols for each incoming score.
inductive Atom where
  | score (reg : Nat)
  | neg
  | pos (offset : Nat)
  | absent
  deriving Repr, DecidableEq, Inhabited

structure State where
  regs : Array Atom
  cc : Option Bool
  deriving Inhabited

def read (s : State) (r : Nat) := s.regs[r]?.getD .absent
def put (s : State) (r : Nat) (u : Atom) := { s with regs := s.regs.setIfInBounds r u }
def start (alt : Bool) := if alt then 3086 else 1184
def slots (alt : Bool) :=
  (List.range 4).flatMap fun j => (List.range 4).map fun b => Slot.mk alt j b
def negReg (alt : Bool) := if alt then 175 else 176
def init (c : Code) (alt : Bool) :=
  let initial : State := ⟨Array.replicate 256 .absent,none⟩
  (slots alt).foldl (fun state r =>
    let d := port c false r
    put state d (.score d)) (put initial (negReg alt) .neg)

-- Evaluate comparison against the normalized nonnegative distance
-- from the lane's first query. All compared offsets are nonnegative.
def step (alt : Bool) (delta : Nat) (s : State) (w : Nat) : Option State := do
  guard (w < radix)
  let d := w/131072%256
  let a := w%512
  let b := w/512%256
  if w == 0x7e000200 + 131072*d + a then
    if a == (if alt then 72 else 91) then return put s d .neg
    guard (256 ≤ a)
    return put s d (read s (a-256))
  if w/2^25 == 54 || w/2^25 == 52 then
    let .pos y := read s b | none
    let sub ← if w/2^25 == 54 then do
        guard (128 ≤ a && a ≤ 192)
        pure (a-128)
      else do
        guard (193 ≤ a && a ≤ 208)
        pure (a-192)
    guard (sub ≤ y)
    return put s d (.pos (y-sub))
  if w/131072 == 0x3ec1 || w/131072 == 0x3ec6 then
    guard (256 ≤ a && b == 163)
    let .pos off := read s (a-256) | none
    return { s with cc := some (if w/131072 == 0x3ec1 then decide (off < delta)
      else decide (delta ≤ off)) }
  if w/2^25 == 0 && 256 ≤ a then
    let cc ← s.cc
    let x := read s (if cc then b else a-256)
    return put s d x
  none

def run (c : Code) (alt : Bool) (delta : Nat) : Option State := do
  let mut s := init c alt
  guard (c[start alt+2]? == some (if alt then 0x68f7243a else 0x690f2640))
  s := put s (if alt then 123 else 135) (.pos 64)
  for i in [start alt+3:start alt+65] do
    let w ← c[i]?
    s ← step alt delta s w
  return s

def testAt (c : Code) (alt : Bool) (delta : Nat) :=
  (run c alt delta).any fun s =>
    (slots alt).all fun r =>
      let v := port c false r
      decide (read s v = if delta ≤ 16*r.comp+r.group then .score v else .neg)

def header (c : Code) (alt : Bool) :=
  c[start alt]? == some (if alt then 0xbf034749 else 0xbf032f41) &&
  c[start alt+1]? == some 0xbf85003f &&
  c[if alt then 2899 else 1060]? ==
    some (two (if alt then 0x7f5e02ff else 0x7f6002ff) QBias.negInf) &&
  c[if alt then 2971 else 1069]? ==
    some (two (if alt then 0xbec800ff else 0xbedb00ff) QBias.negInf)

def check (c : Code) :=
  [false,true].all fun alt => header c alt &&
    (slots alt).all (fun r => let d := port c false r
      matrix (fst c (anchor false r)) && d < 256 &&
      decide (read (init c alt) d = .score d)) &&
    (List.range 192).all (testAt c alt)

def key (s : Slot) (x t : Nat) := CausalGrid.origin false s.alt x + CausalTail.row t
def query (s : Slot) (n t : Nat) := KVStats.row n t s.comp s.group

-- Cut values are the row-tile origin, the lane's four-row offset,
-- and the key position. The scalar test may bypass all 63 vector
-- instructions if the entire key tile is visible.
def cell (c : Code) (s : Slot) (x n t : Nat) : Option Atom := do
  guard (header c s.alt)
  let b := CausalGrid.origin false s.alt x
  let lo := KVStats.tile n
  let u ← if b+64 ≤ lo then some (init c s.alt)
    else run c s.alt (key s x t - (lo+KVHead.low t))
  return read u (port c false s)

variable {c : Code} {s : Slot} {x n t : Nat}

theorem range (hx : x < 2) (ht : t < 256) :
    CausalTail.row t < 64 ∧ key s x t < 192 := by
  unfold key CausalGrid.origin CausalTail.row
  simp only [Bool.false_eq_true,↓reduceIte]
  split <;> omega

theorem exact (ok : check c = true) (slot : s ∈ slots s.alt) (hx : x < 2) (ht : t < 256)
    (n : Nat) : cell c s x n t =
      some (if key s x t ≤ query s n t then .score (port c false s) else .neg) := by
  have pass := List.all_eq_true.mp ok s.alt (by cases s.alt <;> simp)
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at pass
  obtain ⟨⟨head,valid⟩,cases⟩ := pass
  obtain ⟨row,lim⟩ := range (s:=s) hx ht
  simp only [cell,head,guard,↓reduceIte,pure_bind]
  split
  next bypass =>
    have vis : key s x t ≤ query s n t := by unfold key query KVStats.row; omega
    simp [vis,(valid s slot).2]
  next =>
    let d := key s x t - (KVStats.tile n+KVHead.low t)
    have h := cases d (by unfold d; omega)
    cases res : run c s.alt d with
    | none => simp [testAt,res] at h
    | some state =>
      simp only [testAt,res,Option.any_some,List.all_eq_true,decide_eq_true_eq] at h
      have eq := h s slot
      have cond : d ≤ 16*s.comp+s.group ↔ key s x t ≤ query s n t := by
        unfold d query KVStats.row
        omega
      simp only [cond] at eq
      exact congrArg some eq

def first : Slot := ⟨false,0,0⟩
def edit (c : Code) := c.setIfInBounds 1196 0x7d8d477b
def mutation (c : Code) :=
  c[1196]? == some 0x7d83477b && Sync.graph (edit c) == Sync.graph c && !check (edit c) &&
    decide (cell (edit c) first 0 2 0 = some .neg)

def Fault (c : Code) : Prop :=
    Sync.graph (edit c) = Sync.graph c ∧ key first 0 0 = query first 2 0 ∧
    cell c first 0 2 0 = some (.score (port c false first)) ∧
    cell (edit c) first 0 2 0 = some .neg

theorem fault (ok : check c = true) (bad : mutation c = true) : Fault c := by
  simp only [mutation,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bad
  exact ⟨bad.1.1.2,rfl,exact ok (s:=first) (by decide) (by decide) (by decide) 2,bad.2⟩

#print axioms exact
#print axioms fault

def Checked (c : Code) :=
  ∀ s ∈ DeltaUse.slots false, ∀ x t n, x < 2 → t < 256 → n < KVStats.steps x s.alt →
    cell c s x n t = some (if key s x t ≤ query s n t then .score (port c false s) else .neg)

theorem certify (ok : check c = true) : Checked c := by
  intro s mem x t n hx ht _
  have slot : s ∈ slots s.alt := by
    obtain ⟨hj,hb,_⟩ := DeltaUse.limits mem
    cases s with
    | mk alt j b =>
      simp only [slots,List.mem_flatMap,List.mem_range,List.mem_map]
      exact ⟨j,hj,b,hb,rfl⟩
  exact exact ok slot hx ht n

#print axioms certify

end Hcu.Attention.KVMask
