import Hcu.Check.KVMaskInputs
import Hcu.Check.Lanes
namespace Hcu.Attention.QueryMask
open Raw
open DeltaUse (Slot)

-- Relative key position and one of the two clamped query limits.
-- OR of comparisons with the same limit picks the smaller offset.
structure Cut where
  limit : Nat
  pos : Nat
  deriving Repr, DecidableEq, Inhabited

inductive Atom where
  | score (reg : Nat)
  | index (pos : Nat)
  | selected (reg : Nat) (test : Cut)
  | unknown
  deriving Repr, DecidableEq, Inhabited

structure State where
  vg : Array Atom
  sg : Array (Option Cut)
  deriving Inhabited

def read (s : State) (r : Nat) := s.vg[r]?.getD .unknown
def put (s : State) (r : Nat) (x : Atom) := { s with vg := s.vg.setIfInBounds r x }
def flag (s : State) (p : Nat) := s.sg[p]?.getD none
def save (s : State) (p : Nat) (z : Cut) := { s with sg := s.sg.setIfInBounds p (some z) }
def pair (p : Nat) := (p < 104 || p == 106) && p%2 == 0

def writable (r : Nat) := r != 222 && r != 223 && r != 228 && r != 229

def split (s : State) (d a y p : Nat) : Option State := do
  guard (pair p && a == 229 && writable d)
  let .score r := read s y | none
  return put s d (.selected r (← flag s p))

def compare (s : State) (p x y : Nat) : Option State := do
  guard (pair p && (y == 222 || y == 223))
  let .index k := read s x | none
  return save s p ⟨y,k⟩

def step (alt : Bool) (s : State) (w : Nat) : Option State := do
  let u := w%radix
  let y := w/radix-1
  let d := u/131072%256
  let a := u%512
  let b := u/512%256
  let z := u%256
  if w == (if alt then 0x6803c83f else 0x6803c855) then return put s d (.index 64)
  if w == 0x7e000300+131072*d+z then
    guard (writable d)
    return put s d (read s z)
  if w/2^25 == 54 || w/2^25 == 52 then
    let .index k := read s b | none
    let sub ← if w/2^25 == 54 then do
        guard (128 ≤ a && a ≤ 192)
        pure (a-128)
      else do
        guard (193 ≤ a && a ≤ 208)
        pure (a-192)
    guard (sub ≤ k && writable d)
    return put s d (.index (k-sub))
  if w == 0x7d820000+512*b+256+z then return ← compare s 106 z b
  if w == two (0xd0c10000+z) y && y%512 ≥ 256 && y/512 ≥ 256 && y/512 < 512 then
    return ← compare s z (y%256) (y/512%256)
  if w == 131072*d+512*b+256+z then return ← split s d z b 106
  if w == two (0xd1000000+z) y && y%512 ≥ 256 && y/512%512 ≥ 256 then
    return ← split s z (y%256) (y/512%256) (y/262144)
  let p := u/65536%128
  let t := u/256%256
  guard (w == 0x87800000+65536*p+256*t+z && pair p && pair t && pair z)
  let left ← flag s z
  let right ← flag s t
  guard (left.limit == right.limit)
  return save s p ⟨left.limit,min left.pos right.pos⟩

def slots (alt : Bool) :=
  (List.range 8).flatMap fun j => (List.range 4).map fun b => Slot.mk alt j b

def start (alt : Bool) := if alt then 2819 else 929

def init (c : Code) (alt : Bool) :=
  let s : State := ⟨Array.replicate 256 .unknown,Array.replicate 108 none⟩
  (slots alt).foldl (fun u r =>
    let d := LogitPath.port c true r
    put u d (.score d)) s

def run (c : Code) (alt : Bool) : Option State := do
  let mut s := init c alt
  for i in [start alt:start alt+105] do
    s ← step alt s (← c[i]?)
  return s

def expected (s : Slot) := Cut.mk (if s.group < 4 then 222 else 223) (Lanes.score 0 s.comp (s.group%4))

def valid (c : Code) (alt : Bool) := (run c alt).any fun u =>
  (slots alt).all fun s =>
    let r := LogitPath.port c true s
    matrix (fst c (LogitPath.anchor true s)) && r < 256 && writable r &&
    decide (read (init c alt) r = .score r) &&
    decide (read u r = .selected r (expected s))

def trips (alt : Bool) := if alt then 3 else 2

def counts (c : Code) (alt : Bool) (n : Nat) : Option (Nat × Nat × Nat) := do
  let b ← CausalGrid.run c true alt 0
  let seed := if alt then [(57,129),(6,0),(95,129),(54,0),(53,129)]
    else [(6,0),(81,129),(54,0),(3,129)]
  let pcs := if alt then CausalChoice.q1 ++ [2163,2673] ++ List.replicate n 3428
    else CausalChoice.q0 ++ [234,784] ++ List.replicate n 1538
  let f ← CausalChoice.slice c seed pcs
  return (b,← CausalGrid.get f (if alt then 63 else 85) 0,
    ← CausalGrid.get f (if alt then 69 else 93) 0)

-- The scalar instructions select all-ones/zero for both comparisons,
-- AND the masks with EXEC and jump if nonempty. This slice starts
-- with nonempty EXEC. Lengths are 129 and the causal right window 0.
def header (c : Code) (a : Bool) :=
  let atPC := fun i j => if a then j else i
  c[atPC 780 2671]? == some (two 0x7fca02ff QBias.negInf) &&
  c[atPC 921 2811]? == some (atPC 0x8104555d 0x81043f45) &&
  c[atPC 922 2812]? == some (atPC 0xbf030400 0xbf030434) &&
  c[atPC 923 2813]? == some 0x858480c1 &&
  c[atPC 924 2814]? == some (atPC 0xbf040355 0xbf04353f) &&
  c[atPC 925 2815]? == some (atPC 0x858a80c1 0x858680c1) &&
  c[atPC 926 2816]? == some (atPC 0x8684040a 0x86840406) &&
  c[atPC 927 2817]? == some 0x86ea047e &&
  c[atPC 928 2818]? == some (atPC 0xbf870089 0xbf870081) &&
  (Sync.graph c).any fun g =>
    decide (g[start a-1]? = some (.edge (start a) (start a+105)))

structure Inputs where
  bypass : Bool
  base : Nat
  lo : Nat
  hi : Nat
  deriving Repr, BEq, DecidableEq

-- Project live definitions at entry to the comparisons. All vector
-- indices here are small after the length subtraction and addition.
def inputs (c : Code) (a : Bool) (n t : Nat) : Option Inputs := do
  let atPC := fun i j => if a then j else i
  let (b,d,z) ← counts c a n
  guard (b < 256 && 64 ≤ d && d ≤ 192 && z == 0 && t < 256)
  guard (c[2]? == some 0x7eb40500 &&
    c[atPC 400 2319]? == some 0x21a60082 &&
    c[atPC 404 2323]? == some 0x27aa008f &&
    c[atPC 632 2523]? == some (two 0xd2010002 0x75561d3) &&
    c[atPC 692 2584]? == some (atPC 0x68060400 0x68060434) &&
    c[atPC 697 2589]? == some (atPC 0x6c060651 0x6c06065f) &&
    c[atPC 702 2594]? == some (atPC 0x68060603 0x68060635) &&
    c[atPC 708 2600]? == some 0x68140681 &&
    c[atPC 709 2601]? == some (two 0x680606ff 65) &&
    c[atPC 713 2616]? == some 0x260fa68c &&
    c[atPC 714 2606]? == some (atPC 0x19be0603 0x19be0635) &&
    c[atPC 771 2662]? == some (atPC 0x19bc1403 0x19bc1435) &&
    c[atPC 777 2668]? == some (two 0xd20000e4 (atPC 0x41d080e 0x41d080a)))
  let f ← CausalChoice.slice c [(90,64*(t/64))]
    (if a then [2585,2587,2591,2593] else [693,698,700,703])
  let wave ← CausalGrid.get f (atPC 14 10) 0
  let low := ((wave <<< 4)%radix) ||| ((t >>> 2) &&& 12)
  guard (low < 64)
  let i := (b + (((t >>> 2) &&& 48) ||| (t &&& 15)) + radix - 129 + 129)%radix
  return ⟨decide (d+z ≤ b ∧ d < 129),d+low-64,min 129 (i+1),min 129 (i+65)⟩

def origin (a : Bool) := 128*a.toNat
def stop (a : Bool) (n : Nat) := 64*(trips a-n)
def standard (a : Bool) (n t : Nat) : Inputs :=
  let b := origin a
  let d := stop a n
  let i := b + CausalTail.row t
  ⟨decide (d ≤ b ∧ d < 129),d+KVHead.low t-64,min 129 (i+1),min 129 (i+65)⟩

def check (c : Code) :=
  [false,true].all fun a =>
    header c a && valid c a &&
    (List.range (trips a)).all fun n => (List.range 256).all fun t =>
      decide (inputs c a n t = some (standard a n t))

def query (s : Slot) (t : Nat) := QueryStats.row (DeltaUse.site s) t
def key (s : Slot) (n t : Nat) :=
  stop s.alt n - 64 + Lanes.score (t%64) s.comp (s.group%4)

abbrev holds (u : Inputs) (k : Cut) :=
  u.base+k.pos < (if k.limit = 222 then u.lo else u.hi)

theorem orCut (u : Inputs) (x y : Cut) (h : x.limit = y.limit) :
    holds u ⟨x.limit,min x.pos y.pos⟩ ↔ holds u x ∨ holds u y := by
  simp only [holds,h]
  omega

def project (c : Code) (s : Slot) (n t : Nat) : Option KVMask.Atom := do
  guard (header c s.alt)
  let u ← inputs c s.alt n t
  let r := LogitPath.port c true s
  if u.bypass then
    let .score v := read (init c s.alt) r | none
    return .score v
  let .selected v k := read (← run c s.alt) r | none
  return if holds u k then .score v else .neg

variable {c : Code} {s : Slot} {n t : Nat}

theorem visibility (hs : s ∈ DeltaUse.slots true) (hn : n < trips s.alt) (ht : t < 256) :
    let u := standard s.alt n t
    (u.bypass = true → key s n t < 129 ∧ key s n t ≤ query s t) ∧
    (holds u (expected s) ↔ key s n t < 129 ∧ key s n t ≤ query s t) := by
  have hd := (DeltaUse.limits hs).2.1
  have h := (KVHead.selection ht (j:=0) (by decide)).2.1
  have size : 64 ≤ stop s.alt n := by unfold stop; omega
  simp only [standard,holds,expected,query,key,QueryStats.row,DeltaUse.site,QueryStats.start,
    Lanes.score,origin,h]
  by_cases g : s.group < 4
  · simp [g,show ¬4 ≤ s.group by omega]
    constructor
    · intro test
      have passed := of_decide_eq_true test
      omega
    · omega
  · simp [g,show 4 ≤ s.group by omega]
    constructor
    · intro test
      have passed := of_decide_eq_true test
      omega
    · omega

theorem exact (ok : check c = true) (hs : s ∈ DeltaUse.slots true)
    (hn : n < trips s.alt) (ht : t < 256) :
    project c s n t = some (if key s n t < 129 ∧ key s n t ≤ query s t
      then .score (LogitPath.port c true s) else .neg) := by
  have pass := List.all_eq_true.mp ok s.alt (by cases s.alt <;> simp)
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at pass
  obtain ⟨⟨head,valid⟩,index⟩ := pass
  have slot : s ∈ slots s.alt := by
    obtain ⟨hj,hb,_⟩ := DeltaUse.limits hs
    cases s with
    | mk alt j b =>
      simp only [slots,List.mem_flatMap,List.mem_range,List.mem_map]
      exact ⟨j,hj,b,hb,rfl⟩
  cases res : run c s.alt with
  | none => simp [QueryMask.valid,res] at valid
  | some state =>
    simp only [QueryMask.valid,res,Option.any_some,List.all_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at valid
    obtain ⟨⟨_,initOk⟩,exitOk⟩ := valid s slot
    obtain ⟨skip,matchCond⟩ := visibility hs hn ht
    have app {X Y : Type} (v : X) (f : X → Option Y) : (some v >>= f) = f v := rfl
    simp only [project,head,guard,↓reduceIte,pure_bind,index n hn t ht,app,res]
    by_cases bypass : (standard s.alt n t).bypass = true
    · simp [bypass,skip bypass,initOk]
    · simp only [bypass,exitOk,matchCond]
      rfl

def first : Slot := ⟨false,0,0⟩
def edit (c : Code) := c.setIfInBounds 970 0x87ea6a6a
def mutation (c : Code) :=
  c[970]? == some 0x87ea046a && Sync.graph (edit c) == Sync.graph c &&
  !valid (edit c) false && decide (project (edit c) first 1 0 = some .neg)

def Checked (c : Code) :=
  (∀ s ∈ DeltaUse.slots true, ∀ n t, n < trips s.alt → t < 256 →
    project c s n t = some (if key s n t < 129 ∧ key s n t ≤ query s t
      then .score (LogitPath.port c true s) else .neg)) ∧
  Sync.graph (edit c) = Sync.graph c ∧ key first 1 0 = query first 0 ∧
  project c first 1 0 = some (.score (LogitPath.port c true first)) ∧
  project (edit c) first 1 0 = some .neg

theorem certify (ok : check c = true) (bad : mutation c = true) : Checked c := by
  simp only [mutation,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bad
  exact ⟨fun _ hs _ _ hn ht => exact ok hs hn ht,bad.1.1.2,rfl,
    exact ok (s:=first) (n:=1) (t:=0) (by decide) (by decide) (by decide),bad.2⟩

#print axioms certify

end Hcu.Attention.QueryMask
