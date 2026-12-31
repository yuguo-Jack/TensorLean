import Hcu.Check.KVMask
namespace Hcu.Attention.KVMask
open Raw
open DeltaUse (Slot)

-- The slice starts at the two length words (129), workgroup x and
-- lane-local v0. Only the listed scalar and vector definitions are
-- replayed. They must still be live on the actual path.
def counts (c : Code) (alt : Bool) (x n : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let b ← CausalGrid.run c false alt x
  let seeds := if alt then [(46,b),(72,129),(59,129)] else [(56,b),(65,129),(66,129)]
  let pcs := if alt then [2147,2149,2150,2151,2152,2173,2455,2861,2872]
    else [174,177,178,179,180,202,515,963,972]
  let mut f ← CausalChoice.slice c seeds pcs
  let u := if alt then 58 else 64
  let d := if alt then 73 else 65
  let mut endRow := 0
  for i in [:n+1] do
    if 0 < i then
      guard (c[if alt then 2978 else 1075]? == some (0xbe800000+65536*u+d))
      f := f.set! u (← CausalGrid.get f d 0)
    endRow ← CausalGrid.get f u 0
    f ← CausalChoice.step f (← c[if alt then 2986 else 1084]?)
  return (endRow,← CausalGrid.get f d 0,← CausalGrid.get f (if alt then 71 else 47) 0,
    ← CausalGrid.get f 5 0)

def index (c : Code) (alt : Bool) (t offset : Nat) : Option (Nat × Nat) := do
  let atPC := fun i j => if alt then j else i
  guard (c[atPC 425 2377]? == some 0x20560082 &&
    c[atPC 429 2389]? == some (if alt then 0x2614008f else 0x2616008f) &&
    c[atPC 433 2393]? == some (if alt then 0x261656b0 else 0x261856b0) &&
    c[atPC 745 2653]? == some (if alt then 0x2930150b else 0x2932170c) &&
    c[atPC 954 2855]? == some (if alt then 0x680b3005 else 0x680d3205) &&
    c[atPC 960 2860]? == some (if alt then 0x6c0a0a3b else 0x6c0c0c42) &&
    c[atPC 967 2865]? == some (if alt then 0x1b460ac1 else 0x1b460cc1))
  let w ← c[atPC 794 2702]?
  let k := w%512
  guard (128 ≤ k && k ≤ 192 && w == (if alt then 0x27245600 else 0x27265600) + k)
  let r := ((t >>> 2) &&& 48) ||| (t &&& 15)
  let col := max (-1) (CausalTail.signed (((offset+r)%radix + radix - 129)%radix))
  guard (0 ≤ col)
  return ((t >>> 2) &&& (k-128),col.toNat)

def inputs (c : Code) (alt : Bool) (x n t : Nat) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let (u,d,b,k) ← counts c alt x n
  let (low,j) ← index c alt t k
  return (u,d,b,low,j)

def checked (c : Code) :=
  [false,true].all fun alt => (List.range 2).all fun x =>
    (List.range (KVStats.steps x alt)).all fun n => (List.range 256).all fun t =>
      let b := CausalGrid.origin false alt x
      let d := KVStats.tile n
      inputs c alt x n t == some (d+64,d,b+64,KVHead.low t,b+CausalTail.row t)

def project (c : Code) (s : Slot) (x n t : Nat) : Option Atom := do
  guard (header c s.alt)
  let (u,d,b,lo,k) ← inputs c s.alt x n t
  guard (u == d+64)
  let r ← if b ≤ d then some (init c s.alt) else run c s.alt (k-(d+lo))
  return read r (LogitPath.port c false s)

theorem projected {c : Code} (agree : checked c = true) (ok : Checked c)
    {s x n t} (hs : s ∈ DeltaUse.slots false) (hx : x < 2) (ht : t < 256)
    (hn : n < KVStats.steps x s.alt) :
    project c s x n t = some (if key s x t ≤ query s n t then .score (LogitPath.port c false s) else .neg) := by
  simp only [checked,List.all_eq_true,List.mem_range,beq_iff_eq] at agree
  rw [← ok s hs x t n hx ht hn]
  have app {X Y : Type} (v : X) (f : X → Option Y) : (some v >>= f) = f v := rfl
  simp only [project,cell,key,agree s.alt (by cases s.alt <;> simp) x hx n hn t ht,app,beq_self_eq_true,guard,↓reduceIte,pure_bind]

def editLane (c : Code) := c.setIfInBounds 794 0x27265688
def changed (c : Code) :=
  c[794]? == some 0x2726568c && Sync.graph (editLane c) == Sync.graph c &&
    check (editLane c) && !checked (editLane c) &&
    decide (project (editLane c) first 0 2 17 = some .neg)

def Certificate (c : Code) :=
  (∀ s ∈ DeltaUse.slots false, ∀ x t n, x < 2 → t < 256 → n < KVStats.steps x s.alt →
    project c s x n t = some (if key s x t ≤ query s n t then .score (LogitPath.port c false s) else .neg)) ∧
  Sync.graph (editLane c) = Sync.graph c ∧ key first 0 17 = 1 ∧ query first 2 17 = 4 ∧
  project c first 0 2 17 = some (.score (LogitPath.port c false first)) ∧
  project (editLane c) first 0 2 17 = some .neg

theorem inputsChecked {c : Code} (ok : Checked c) (agree : checked c = true)
    (diff : changed c = true) : Certificate c := by
  simp only [changed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at diff
  refine ⟨fun _ h _ _ _ a b d => projected agree ok h a b d,diff.1.1.1.2,rfl,rfl,?_,diff.2⟩
  exact projected agree ok (s:=first) (by decide) (by decide) (by decide) (by decide)

#print axioms inputsChecked

end Hcu.Attention.KVMask
