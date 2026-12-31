import Hcu.Check.Butterfly
import Hcu.Check.LSE

namespace Hcu.Attention.Delta
open Butterfly

-- The dense dot kernel has one block per head and four stripes per
-- thread. The projection keeps the DTK instruction indices, register
-- operands and resolved branch targets. F32 expression trees and
-- butterfly operands are extracted independently by the dot verifier.
inductive Op where
  | arg | mv | pair | sel | sel2 | shl | shl2 | shr | sign | band | vor | both | either | inv
  | mul | upper | add | sub | low | high | mad | eq | ne | eq2 | ne2 | le | bit0
  | gt | vle | veq | bz | bnz | vz | ez | save | read | write | kill | skip | halt
  deriving BEq, Repr, Inhabited

structure Inst where
  op : Op
  dst : Nat
  x : Nat
  y : Nat
  z : Nat
  aux : Nat
  deriving Repr, Inhabited

-- The base pointer is universally quantified, not instantiated at a
-- convenient alignment. A high add consumes the pending low add only
-- when the base, old displacement and carry register agree.
inductive Word where
  | num (n : Nat)
  | lo (port off : Nat)
  | hi (port off : Nat)
  | carry (port off step : Nat)
  | lost
  deriving BEq, Repr, Inhabited

abbrev File := Array Word
def mask := 2^32-1
def get (f : File) (i : Nat) : Word :=
  if i >= 512 then .num (i-512) else f[i]?.getD .lost

def put2 (f : File) (i : Nat) (x y : Word) := (f.set! i x).set! (i+1) y
def bits (b : Bool) := Word.num (if b then mask else 0)
def pair (f : File) (i : Nat) := get f i == get f (i+1)

def arg : Nat → Word
  | 0x280 => .lo 0 0 | 0x284 => .hi 0 0  -- dO
  | 0x70 => .lo 1 0 | 0x74 => .hi 1 0    -- O
  | 0x318 => .lo 2 0 | 0x31c => .hi 2 0  -- Delta
  | 0x88 | 0x2c0 | 0xb4 | 0xc4 => .num 128
  | 0x90 | 0x2c8 | 0x238 => .num 64
  | 0x8c | 0x94 | 0x2c4 | 0x2cc | 0x128 | 0x12c | 0x228 => .num 0
  | 0x1c4 => .num 0x3f800000
  | _ => .lost

def plus (f : File) (d flag : Nat) (x y : Word) : Option File := do
  match x,y with
  | .lo p u,.num v | .num v,.lo p u =>
    guard (u+v < 2^32)
    return (f.set! d (.lo p (u+v))).set! flag (.carry p u v)
  | .num u,.num v =>
    return (f.set! d (.num ((u+v)%2^32))).set! flag (.num ((u+v)/2^32))
  | _,_ => none

def plusHigh (f : File) (d flag : Nat) (x y : Word) : Option File := do
  match x,y,get f flag with
  | .hi p u,.num 0,.carry q a v | .num 0,.hi p u,.carry q a v =>
    guard (p == q && u == a)
    return (f.set! d (.hi p (u+v))).set! flag .lost
  | .num u,.num v,.num b =>
    guard (b < 2)
    return (f.set! d (.num ((u+v+b)%2^32))).set! flag .lost
  | _,_,_ => none

def wide (f : File) (i : Nat) : Option Nat := do
  let .num u := get f i | none
  if i >= 512 then return u
  let .num v := get f (i+1) | none
  return u+v*2^32

def split (f : File) (d n : Nat) := put2 f d (.num (n%2^32)) (.num (n/2^32%2^32))

def alu (f : File) (i : Inst) : Option File := do
  let d := i.dst
  let a := get f i.x
  let b := get f i.y
  let cc := get f 254
  match i.op with
  | .arg =>
    guard (i.y == 4)
    let mut g := f
    for j in [:i.z] do g := g.set! (d+j) (arg (i.x+4*j))
    return g
  | .mv => return f.set! d a
  | .pair => return put2 f d a (if i.x >= 512 then a else get f (i.x+1))
  | .sel | .sel2 =>
    guard (cc == .num 0 || cc == .num 1)
    let v := if cc == .num 1 then a else b
    if i.op == .sel then return f.set! d v
    guard (i.x >= 512 && i.y >= 512)
    return put2 f d v v
  | .eq2 | .ne2 =>
    let u ← wide f i.x
    let v ← wide f i.y
    return f.set! 254 (.num (if (u == v) == (i.op == .eq2) then 1 else 0))
  | .both | .inv | .either =>
    guard (pair f i.x && (i.y >= 512 || pair f i.y))
    let .num u := a | none
    let .num v := b | none
    let w := if i.op == .both then u &&& v else if i.op == .inv then u ^^^ v else u ||| v
    return (put2 f d (.num w) (.num w)).set! 254 (.num (if w == 0 then 0 else 1))
  | .low => plus f d i.z a b
  | .high => plusHigh f d i.z a b
  | .shl2 =>
    let u ← wide f i.x
    let .num v := b | none
    return split f d (u*2^(v%64))
  | .mad =>
    let .num u := a | none
    let .num v := b | none
    let f' := put2 f i.aux .lost .lost
    if let .lo p off := get f i.z then
      guard (get f (i.z+1) == .hi p off && off+u*v < 2^32)
      return put2 f' d (.lo p (off+u*v)) (.hi p (off+u*v))
    -- Only the low limb of the high-stride correction is live.
    if u*v == 0 && i.z < 512 then return put2 f' d (get f i.z) .lost
    return split f' d ((← wide f i.z) + u*v)
  | .mul | .upper =>
    if a == .num 0 || b == .num 0 then return f.set! d (.num 0)
    let .num u := a | none
    let .num v := b | none
    return f.set! d (.num (if i.op == .mul then u*v%2^32 else u*v/2^32))
  | .add =>
    if a == .lost || b == .lost then return f.set! d .lost
    if a == .num 0 then return f.set! d b
    if b == .num 0 then return f.set! d a
    let .num u := a | none
    let .num v := b | none
    return f.set! d (.num ((u+v)%2^32))
  | .sub | .sign | .shl | .shr | .band =>
    let .num u := a | return f.set! d .lost
    let .num v := b | return f.set! d .lost
    if i.op == .sign then
      guard (v == 31)
      return f.set! d (bits (u >= 2^31))
    let r := match i.op with
      | .sub => (u+2^32-v)%2^32
      | .shl => u*2^(v%32)%2^32
      | .shr => u/2^(v%32)
      | _ => u &&& v
    return f.set! d (.num r)
  | .gt | .vle | .veq | .le | .eq | .ne | .bit0 =>
    let .num u := a | none
    let .num v := b | none
    if i.op == .gt || i.op == .le || i.op == .vle then guard (u < 2^31 && v < 2^31)
    let c := match i.op with
      | .gt => decide (u > v)
      | .le | .vle => decide (u ≤ v)
      | .ne => u != v
      | .bit0 => !(u.testBit v)
      | _ => u == v
    if d == 254 then return f.set! d (.num (if c then 1 else 0))
    return put2 f d (bits c) (bits c)
  | .kill =>
    let mut g := f
    for j in [:i.x] do g := g.set! (d+j) .lost
    return g
  | .skip => return f
  | _ => none

def row (t j : Nat) := t/8 + 32*j
def input (h t j : Nat) := 256*row t j + 128*h + 16*(t%8)
def output (h t j : Nat) := 512*h + 4*row t j

-- (instruction, matrix number, byte displacement). 0/1 are reads,
-- 2 is a write. Enumerate stripes rather than assigning one per wave.
abbrev Event := Nat × Nat × Nat

def loadPC (j : Nat) := [183,208,234,258,277,298,321,339][j]?.getD 0
def storePC (j : Nat) := [406,430,455,478][j]?.getD 0

def events (h t : Nat) : List Event :=
  ((List.range 8).map fun j => (loadPC j,j/4,input h t (j%4))) ++
  if t%8 = 0 then (List.range 4).map fun j => (storePC j,2,output h t j) else []

-- At the eight load branches every lane must participate. At the four
-- store branches every eighth lane participates, so EXECZ cannot jump.
-- The original VCC and saved EXEC are read, not inferred from a store.
def walk (c : Array Inst) (h t : Nat) : Except Nat (List Event) := do
  let mut log : List Event := []
  let mut f : File := Array.replicate 512 .lost
  f := put2 (f.set! 8 (.num h)) 6 (.num 0) (.num 0)
  f := put2 (f.set! 256 (.num t)) 126 (bits true) (bits true)
  let mut next := 0
  let mut reads := 0
  let mut writes := 0
  let mut saves := 0
  let mut gates := 0
  for pc in [:c.size] do
    if pc < next then continue
    let i := c[pc]!
    let d := i.dst
    match i.op with
    | .bz | .bnz | .vz =>
      let cc := if i.op == .vz then 106 else 254
      let .num v := get f cc | throw pc
      unless (if i.op == .vz then pair f cc && (v == mask || v == 0) else v ≤ 1) do throw pc
      if (v == 0) != (i.op == .bnz) then
        unless pc < d && d < c.size do throw pc
        next := d
    | .save =>
      unless get f 126 == bits true && pair f 126 && pair f i.x &&
          get f i.x == bits (saves < 8 || t%8 == 0) do throw pc
      f := put2 (put2 f d (bits true) (bits true)) 126 (get f i.x) (get f i.x)
      saves := saves+1
    | .ez =>
      unless saves == gates+1 && d > pc && d < c.size do throw pc
      gates := gates+1
    | .read =>
      let p := reads/4
      let n := input h t (reads%4)
      unless gates == reads+1 && reads < 8 && get f 126 == bits true && pair f 126 &&
        get f i.x == .lo p n && get f (i.x+1) == .hi p n do throw pc
      let .lo p' u := get f i.x | throw pc
      for j in [:4] do f := f.set! (d+j) .lost
      log := (pc,p',u)::log
      reads := reads+1
    | .write =>
      let off := 512*h
      unless gates == writes+9 && reads == 8 && writes < 4 && get f 33 == .num 0x3f800000 &&
        get f 126 == bits (t%8 == 0) && pair f 126 && get f i.x == .lo 2 off &&
        get f (i.x+1) == .hi 2 off && get f d == .num (4*(t/8)) &&
        i.y == 128*writes do throw pc
      if get f 126 == bits true then
        let .lo p' u := get f i.x | throw pc
        let .num v := get f d | throw pc
        log := (pc,p',u+v+i.y)::log
      writes := writes+1
    | .halt =>
      unless pc+1 == c.size && saves == 12 && gates == 12 && writes == 4 do throw pc
      return log.reverse
    | _ =>
      let some g := alu f i | throw pc
      f := g
  throw c.size

def accepted (c : Array Inst) : Bool :=
  (List.range 2).all fun h => (List.range 256).all fun t => decide ((walk c h t).toOption = some (events h t))

def Replayed (c : Array Inst) := ∀ h t, h < 2 → t < 256 → (walk c h t).toOption = some (events h t)

theorem replay {c} (ok : accepted c = true) : Replayed c := by
  simp only [accepted,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact fun h t hh ht => ok h hh t ht


def owner (r : Nat) := 8*(r%32)

def Written (c : Array Inst) (h r : Nat) :=
  ∃ log, (walk c h (owner r)).toOption = some log ∧
    (storePC (r/32),2,512*h+4*r) ∈ log ∧
    ∀ h' t pc xs, h' < 2 → t < 256 → (walk c h' t).toOption = some xs →
      (pc,2,512*h+4*r) ∈ xs → h' = h ∧ t = owner r ∧ pc = storePC (r/32)

theorem writer {c h r} (ok : Replayed c) (hh : h < 2) (hr : r < 128) :
    Written c h r := by
  refine ⟨_,ok h (owner r) hh (by unfold owner; omega),?_,?_⟩
  · unfold events
    simp only [show owner r % 8 = 0 by unfold owner; omega, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨r/32,List.mem_range.mpr (by omega),?_⟩)
    simp only [output,owner,row,Prod.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩
  intro h' t pc xs ha ht run mem
  rw [ok h' t ha ht,Option.some.injEq] at run
  rw [← run,events] at mem
  rcases List.mem_append.mp mem with a|b
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp a
    simp only [List.mem_range,Prod.mk.injEq] at hj e
    omega
  split at b
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp b
    simp only [List.mem_range,Prod.mk.injEq,output,row] at hj e
    unfold owner
    have : j = r/32 := by omega
    exact ⟨by omega,by omega,e.1.symm.trans (congrArg storePC this)⟩
  · simp at b

-- One dO and one O packet contain exactly the pair for this column.
theorem pairAt {c h r d} (ok : Replayed c) (hh : h < 2) (hr : r < 128) (hd : d < 64) :
    let t := owner r + d/8
    let j := r/32
    ∃ log u, t < 256 ∧ (walk c h t).toOption = some log ∧
      (loadPC j,0,u) ∈ log ∧ (loadPC (j+4),1,u) ∈ log ∧
      u+2*(d%8) = 256*r+128*h+2*d ∧ u+16 ≤ 32768 := by
  intro t j
  have ht : t < 256 := by unfold t owner; omega
  refine ⟨_,input h t j,ht,ok h t hh ht,?_,?_,?_⟩
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by unfold j; omega),?_⟩)
    rw [Nat.mod_eq_of_lt (show j < 4 by unfold j; omega),Nat.div_eq_of_lt (show j < 4 by unfold j; omega)]
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨j+4,List.mem_range.mpr (by unfold j; omega),?_⟩)
    rw [show (j+4)%4 = j by unfold j; omega,show (j+4)/4 = 1 by unfold j; omega]
  unfold input row t owner j
  omega

def Consumes (c : Array Inst) (k : Nat) (s : Fetch.State) :=
  ∀ (base : Fetch.Port → Nat), base .delta + 1024 ≤ 2^64 →
    ∀ h t n, h < 2 → t < 256 → n < Fetch.statCount k → Fetch.statPort k n = .delta →
    ∀ i, i < (if k == 1 then 4 else 1) →
    ∃ ptr, s.stats[n]?.bind (fun e => Fetch.address base e h 0 t) = some ptr ∧
      Written c h (Fetch.statRow k n t+i) ∧
      ptr+4*i = base .delta + 512*h + 4*(Fetch.statRow k n t+i)

theorem consume {c k s} (dot : Replayed c) (ok : Fetch.Complete k s) : Consumes c k s := by
  intro base mem h t n hh ht hn port i hi
  have result := Fetch.statPhysical ok base h t n hh ht hn (port ▸ mem)
  dsimp only at result
  rw [port] at result
  exact ⟨_,result.2.2.2,writer dot hh (by have := result.1; omega),by omega⟩

-- Reuse the very same entry run for both statistics and the output.
open Output in
def Uses (c : Array Inst) (code : Raw.Code) (p : Dense.Program) (k : Nat) :=
  ∀ o, kind o = k → ∀ choices, ∃ g t, Sync.graph code = some g ∧
    Entry.run code p g k choices Entry.fuel (Entry.start k 0) = some t ∧
    LSE.Consumes k t.fetch ∧ Consumes c k t.fetch

theorem uses {c code p k rs ev} (dot : Replayed c) (checked : StoreJoin.Checked code p k rs ev) :
    Uses c code p k := by
  intro o ho choices
  subst k
  obtain ⟨g,_,_,_,_,_,graph,_,_,_,_,_,_,reach,_⟩ :=
    checked.2.2.2.2 o rfl 0 0 0 (by decide) (by decide) (by decide) choices (fun _ => false)
  obtain ⟨t,run,_,_,_,_,_,fetch,_⟩ := reach
  refine ⟨g,t,graph,?_,LSE.consume fetch,consume dot fetch⟩
  cases o <;> exact run

end Hcu.Attention.Delta

namespace Hcu.Attention.Delta
open Butterfly

abbrev Pairs := Nat → List (Nat × Nat)
def paired (ps : Pairs) :=
  (List.range 4).all fun j => decide (Valid (8,j,ps j))

def Checked (c : Array Inst) (ps : Pairs) := Replayed c ∧ ∀ j, j < 4 → Valid (8,j,ps j)

theorem certify {c ps} (ok : accepted c = true ∧ paired ps = true) : Checked c ps := by
  simp only [paired,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact ⟨replay ok.1,ok.2⟩

end Hcu.Attention.Delta
