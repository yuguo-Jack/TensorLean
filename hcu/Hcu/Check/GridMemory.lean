import Hcu.Check.GridEntry

namespace Hcu.Contiguous.GridMemory
open Attention Raw Entry Dispatch

-- A flat immutable image of aligned 16-bit elements. Only the destination
-- is writable. The independent inverse decoder has no access to writer,
-- the launch descriptors, the wave number, or the chosen expert.
structure Inputs (α : Type) (m : Nat) where
  tokens : Fin (256*m) → Fin 4096 → α
  weights : Fin 4 → Fin 4096 → Fin 4096 → α

variable {α : Type} {m : Nat}

def read (d : Inputs α m) (p : Nat) : Option α := do
  guard (p%2 == 0)
  if weight ≤ p ∧ p < weight + 2*4*4096*4096 then
    let u := (p-weight)/2
    if h : u/16777216 < 4 then
      return d.weights ⟨_,h⟩ ⟨u/4096%4096,by omega⟩ ⟨u%4096,by omega⟩
    none
  else
    guard (token ≤ p)
    let u := (p-token)/2
    if h : u/4096 < 256*m then
      return d.tokens ⟨_,h⟩ ⟨u%4096,by omega⟩
    none

theorem readA (d : Inputs α m) (e : Fin 4) (j k : Fin 4096) :
    read d (sourceA e j k) = some (d.weights e j k) := by
  let u := (sourceA e j k-weight)/2
  have a : sourceA e j k%2 = 0 := by unfold sourceA weight; omega
  have b : weight ≤ sourceA e j k ∧ sourceA e j k < weight+2*4*4096*4096 := by
    unfold sourceA weight; omega
  have c : u / 16777216 = e.val := by unfold u sourceA; omega
  have x : u / 4096 % 4096 = j.val := by unfold u sourceA; omega
  have y : u % 4096 = k.val := by unfold u sourceA; omega
  have z : u / 16777216 < 4 := by omega
  unfold u at z
  simp [read,a,b.1,b.2,z,guard]
  congr 1
  · exact Fin.ext c
  · exact Fin.ext x
  · exact Fin.ext y

theorem readB (d : Inputs α m) (i : Fin (256*m)) (k : Fin 4096) :
    read d (sourceB i k) = some (d.tokens i k) := by
  let u := (sourceB i k-token)/2
  have a : sourceB i k%2 = 0 := by unfold sourceB token; omega
  have b : ¬(weight ≤ sourceB i k ∧ sourceB i k < weight+2*4*4096*4096) := by
    unfold sourceB token weight; omega
  have c : token ≤ sourceB i k := by unfold sourceB; omega
  have x : u / 4096 = i.val := by unfold u sourceB; omega
  have y : u % 4096 = k.val := by unfold u sourceB; omega
  have z : u / 4096 < 256*m := by omega
  unfold u at z
  simp [read,a,b,c,z,guard]
  congr 1 <;> apply Fin.ext <;> assumption

-- The only input describing the group selection is the raw table. Each
-- wave reads it using its own entry state. Fetch returns weight first.
def access (c : Code) (g : Sync.Graph) (ext : Bool) (m : Nat)
    (rows : Nat → Nat) (i j u : Nat) : Option (Nat × Nat × Nat) := do
  let (b,t,r) := writer m i j
  let consumer ← (runWith c g ext m b (t/64) (memory m rows)).toOption
  let producer ← (runWith c g ext m b (supply t u) (memory m rows)).toOption
  let (a,z) ← fetch producer consumer t r u
  return (← store consumer t r,a,z)

def operands (c : Code) (g : Sync.Graph) (ext : Bool) (d : Inputs α m)
    (rows : Nat → Nat) (i j u : Nat) : Option (Nat × α × α) := do
  let (dst,a,z) ← access c g ext m rows i j u
  return (dst,← read d z,← read d a)

theorem route {c g ext i j rows}
    (table : FromTable c g ext m i j rows)
    (cell : Cell c g ext m (rows (i/256*256)) i j) (u : Nat) (hu : u < 4096) :
    access c g ext m rows i j u = some (atCell output 4096 i j,
      sourceA (rows (i/256*256)) j (Feed.logical u),sourceB i (Feed.logical u)) := by
  let t := Interior.owner (i%256) (j%256)
  obtain ⟨ht,_⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  change t < 512 at ht
  obtain ⟨z,hz,_,_,dst,_,each⟩ := cell
  obtain ⟨a,ha,_,fetching,_⟩ := each u hu
  obtain ⟨z',runZ,preZ,_⟩ := table (t/64) (by omega)
  obtain ⟨a',runA,preA,_⟩ := table (supply t u) (by unfold supply; omega)
  obtain rfl := Entry.unique hz preZ
  obtain rfl := Entry.unique ha preA
  unfold t at runZ runA
  simp only [access,writer,runZ,runA,
    Except.toOption,Option.bind_eq_bind,Option.bind_some,fetching,dst,Option.pure_def]

def Supplied (c : Code) :=
  ∃ g, graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ (ext : Bool) (rows : Nat → Nat)
    (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4), rows (i.val/256*256) = e.val →
    FromTable c g ext m i j rows ∧
    ∀ (α : Type) (d : Inputs α m) u, u < 4096 →
      ∃ k : Fin 4096, k.val = Feed.logical u ∧
        operands c g ext d rows i j u = some (atCell output 4096 i j,d.tokens i k,d.weights e j k)

theorem supplied {c} (ok : Reading c) : Supplied c := by
  obtain ⟨g,hg,all⟩ := ok
  refine ⟨g,hg,?_⟩
  intro m hm ext rows i j e label
  obtain ⟨tbl,cell⟩ := all m hm ext i j rows i.isLt j.isLt (by rw [label]; exact e.isLt)
  refine ⟨tbl,?_⟩
  intro α d u hu
  let k : Fin 4096 := ⟨Feed.logical u,by unfold Feed.logical Masked.logicalK; omega⟩
  refine ⟨k,rfl,?_⟩
  have hit := route tbl cell u hu
  rw [label] at hit
  simp only [operands,hit,Option.bind_eq_bind,Option.bind_some,← show k.val = Feed.logical u from rfl,
    readA,readB,Option.pure_def]

#print axioms route
#print axioms supplied
end Hcu.Contiguous.GridMemory
