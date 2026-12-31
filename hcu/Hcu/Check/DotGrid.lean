import Hcu.Check.Wide
import Hcu.Sem.Rendezvous

namespace Hcu.Attention.DotGrid
open Delta

-- A geometry selects an actual projection. x is the row block, h the
-- head. Work items in different blocks may be arbitrarily interleaved.
def blocks (wide : Bool) := if wide then 2 else 1
def bytes (wide : Bool) := if wide then 66048 else 32768
def size (wide : Bool) := if wide then 2048 else 1024

structure Thread where
  h : Nat
  x : Nat
  t : Nat
  deriving DecidableEq, Repr

def threads (w : Bool) := (List.range 2).flatMap fun h =>
  (List.range (blocks w)).flatMap fun x =>
    (List.range 256).map fun t => Thread.mk h x t

theorem member (w : Bool) (a : Thread) :
    a ∈ threads w ↔ a.h < 2 ∧ a.x < blocks w ∧ a.t < 256 := by
  cases a
  simp [threads]
  constructor
  · rintro ⟨_,hh,_,hx,_,ht,rfl,rfl,rfl⟩
    exact ⟨hh,hx,ht⟩
  rintro ⟨hh,hx,ht⟩
  exact ⟨_,hh,_,hx,_,ht,rfl,rfl,rfl⟩

def run (w : Bool) (c : Array Inst) (a : Thread) :=
  if w then (Wide.run c a.h a.x a.t).toOption else (walk c a.h a.t).toOption

def log (w : Bool) (c : Array Inst) (a : Thread) := (run w c a).getD []

def Finished (w : Bool) (c : Array Inst) :=
  ∀ a ∈ threads w, run w c a = some (log w c a)

def total (w : Bool) (c : Array Inst) :=
  (threads w).flatMap fun a => log w c a

def joint (w : Bool) (c : Array Inst) :=
  (threads w).map fun a => (log w c a).map fun e => (e.1,true)

-- SIMT exchange and wait progress are assumed in the projection. There
-- are no workgroup barriers in either dot program.
theorem progress (w c) : Rendezvous.Safe (joint w c) := by
  refine Rendezvous.safe ⟨[],?_⟩
  intro xs hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  induction log w c a with
  | nil => rfl
  | cons e es ih => exact ih

def Tested (w : Bool) (c : Array Inst) :=
  if w then Wide.Replayed c else Delta.Replayed c

def Present (w c) (a : Thread) (pc p u : Nat) :=
  a ∈ threads w ∧ (pc,p,u) ∈ log w c a

theorem finish {w c} (ok : Tested w c) : Finished w c := by
  intro a ha
  obtain ⟨hh,hx,ht⟩ := (member _ _).mp ha
  cases w
  · change Delta.Replayed c at ok
    simp [log,run,ok _ _ hh ht]
  change Wide.Replayed c at ok
  simp [log,run,ok _ _ _ hh hx ht]

def Writer (w : Bool) (u : Nat) :=
  if w then Thread.mk (u/1024) (u%1024/512) (8*(u%128/4))
  else Thread.mk (u/512) 0 (8*(u%128/4))

def store (w : Bool) (u : Nat) :=
  if w then Wide.storePC (u%512/128) else Delta.storePC (u%512/128)

def Range (w : Bool) (a : Thread) (pc p u : Nat) :=
  (p < 2 ∧ u%16 = 0 ∧ u+16 ≤ bytes w) ∨
  (p = 2 ∧ u%4 = 0 ∧ u+4 ≤ size w ∧ a = Writer w u ∧ pc = store w u)

theorem limits {w c a pc p u} (ok : Tested w c) (mem : Present w c a pc p u) :
    Range w a pc p u := by
  obtain ⟨ha,m⟩ := mem
  obtain ⟨hh,hx,ht⟩ := (member _ _).mp ha
  cases w
  · change Delta.Replayed c at ok
    change a.x < 1 at hx
    simp only [log,run,↓reduceIte,Bool.false_eq_true,ok _ _ hh ht,Option.getD_some,
      Delta.events,List.mem_append] at m
    rcases m with l|r
    · obtain ⟨i,hi,e⟩ := List.mem_map.mp l
      simp only [List.mem_range,Prod.mk.injEq,Delta.input,Delta.row] at hi e
      left
      change _ ∧ _ ∧ _ ≤ 32768
      omega
    split at r
    · obtain ⟨i,hi,e⟩ := List.mem_map.mp r
      simp only [List.mem_range,Prod.mk.injEq,Delta.output,Delta.row] at hi e
      right
      refine ⟨by omega,by omega,show u+4 ≤ 1024 by omega,?_,?_⟩
      · cases a; simp [Writer] at *; omega
      simp [store,show u%512/128 = i by omega,e.1]
    simp at r
  change Wide.Replayed c at ok
  simp only [log,run,↓reduceIte,ok _ _ _ hh hx ht,Option.getD_some,Wide.events,List.mem_append] at m
  rcases m with l|r
  · obtain ⟨i,hi,e⟩ := List.mem_map.mp l
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,Prod.mk.injEq,Wide.offset] at hi e
    left
    change _ ∧ _ ∧ _ ≤ 66048
    omega
  split at r
  · obtain ⟨i,hi,e⟩ := List.mem_map.mp r
    change a.x < 2 at hx
    simp only [List.mem_range,Prod.mk.injEq,Wide.row] at hi e
    right
    refine ⟨by omega,by omega,show u+4 ≤ 2048 by omega,?_,?_⟩
    · cases a; simp [Writer] at *; omega
    simp [store,show u%512/128 = i by omega,e.1]
  simp at r

theorem coverage {w c} (ok : Tested w c) (u : Nat) (align : u%4 = 0) (lt : u < size w) :
    (store w u,2,u) ∈ total w c := by
  cases w
  · change Delta.Replayed c at ok
    change u < 1024 at lt
    obtain ⟨xs,hx,here,_⟩ := Delta.writer (h := u/512) (r := u%512/4) ok (by omega) (by omega)
    refine List.mem_flatMap.mpr ⟨⟨u/512,0,Delta.owner (u%512/4)⟩,(member _ _).mpr ?_,?_⟩
    · simp [blocks,Delta.owner]; omega
    simp [log,run,hx,store]
    rw [show 512*(u/512)+4*(u%512/4) = u by omega,show u%512/4/32 = u%512/128 by omega] at here
    exact here
  change Wide.Replayed c at ok
  change u < 2048 at lt
  obtain ⟨xs,hx,here,_⟩ := Wide.writer (h := u/1024) (r := u%1024/4) ok (by omega) (by omega)
  refine List.mem_flatMap.mpr ⟨⟨u/1024,u%1024/4/128,Wide.owner (u%1024/4)⟩,(member _ _).mpr ?_,?_⟩
  · simp [blocks,Wide.owner]; omega
  simp [log,run,hx,store]
  rw [show 1024*(u/1024)+4*(u%1024/4) = u by omega,show Wide.stripe (u%1024/4) = u%512/128 by unfold Wide.stripe; omega] at here
  exact here

end Hcu.Attention.DotGrid

namespace Hcu.Attention.DotGrid
open Delta

abbrev Base := Nat → Nat

def ABI (w : Bool) (base : Base) :=
  base 2 + size w ≤ 2^64 ∧ base 2 % 4 = 0 ∧
  ∀ p, p < 2 → base p + bytes w ≤ 2^64 ∧ base p % 16 = 0 ∧
    (base p + bytes w ≤ base 2 ∨ base 2 + size w ≤ base p)

abbrev Touch (base : Base) (p u address : Nat) :=
  base p + u ≤ address ∧ address < base p + u + (if p = 2 then 4 else 16)

def DRF (w c base) :=
  ∀ a b pc qc p u v z,
    Present w c a pc 2 u → Present w c b qc p v →
    Touch base 2 u z → Touch base p v z →
    a = b ∧ pc = qc ∧ p = 2 ∧ u = v

theorem disjoint {w c base} (ok : Tested w c) (valid : ABI w base) :
    DRF w c base := by
  intro a b pc qc p u v z ha hb ta tb
  have wa := limits ok ha
  have wb := limits ok hb
  simp only [Range, Nat.lt_irrefl,false_and,false_or,true_and] at wa wb
  unfold Touch at ta tb
  simp only [↓reduceIte] at ta
  rcases wb with read|write
  · have sep := (valid.2.2 p read.1).2.2
    have h : p ≠ 2 := by omega
    simp only [h,↓reduceIte] at tb
    omega
  obtain ⟨rfl,_,_,rfl,rfl⟩ := write
  simp only [↓reduceIte] at tb
  rw [wa.2.2.1,wa.2.2.2,show u = v by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Each event retires one whole aligned FP32 write or leaves the byte
-- alone. Reading a previously read input does not change its value.
abbrev Memory := Nat → UInt8
abbrev Result := Nat → Nat → UInt8

def update (base : Base) (word : Result) (mem : Memory) (e : Event) : Memory :=
  fun z => if e.2.1 = 2 ∧ Touch base 2 e.2.2 z then
    word (e.2.2/4) (z-(base 2+e.2.2)) else mem z

def written (base : Base) (es : List Event) (z : Nat) :=
  ∃ pc u, (pc,2,u) ∈ es ∧ Touch base 2 u z

theorem hit {base es z} (writes : written base es z)
    (aligned : ∀ pc u, (pc,2,u) ∈ es → u%4 = 0) (word : Result) (m : Memory) :
    es.foldl (update base word) m z = word ((z-base 2)/4) ((z-base 2)%4) := by
  have once (pc u) (h : (pc,2,u) ∈ es) (hz : Touch base 2 u z) :
      word (u/4) (z-(base 2+u)) = word ((z-base 2)/4) ((z-base 2)%4) := by
    have := aligned pc u h
    simp only [Touch,↓reduceIte] at hz
    congr 1 <;> omega
  clear aligned
  suffices ∀ xs : List Event, (∀ e ∈ xs, e ∈ es) →
      ∀ mem : Memory, (written base xs z ∨ mem z = word ((z-base 2)/4) ((z-base 2)%4)) →
      xs.foldl (update base word) mem z = word ((z-base 2)/4) ((z-base 2)%4) from
    this es (fun _ => id) m (.inl writes)
  intro xs
  induction xs with
  | nil =>
    intro _ mem h
    exact h.resolve_left (by simp [written])
  | cons e xs ih =>
    intro subset mem h
    apply ih (fun _ k => subset _ (.tail e k))
    by_cases found : written base xs z
    · exact .inl found
    right
    obtain ⟨pc,p,u⟩ := e
    simp only [update]
    split
    · next yes =>
        obtain ⟨rfl,hz⟩ := yes
        exact once pc u (subset _ (.head _)) hz
    next no =>
      apply h.resolve_left
      rintro ⟨q,v,hm,t⟩
      rcases List.mem_cons.mp hm with eq|tail
      · cases eq
        exact no ⟨rfl,t⟩
      exact found ⟨q,v,tail,t⟩

theorem miss {base es z} (no : ¬written base es z) (word : Result) (m : Memory) :
    es.foldl (update base word) m z = m z := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    have tail : ¬ written base es z := by
      rintro ⟨pc,u,h,t⟩
      exact no ⟨pc,u,.tail _ h,t⟩
    obtain ⟨pc,p,u⟩ := e
    rw [List.foldl_cons,ih tail]
    simp only [update]
    split
    · next yes =>
        obtain ⟨rfl,t⟩ := yes
        exact False.elim (no ⟨pc,u,.head _,t⟩)
    rfl

def Frame (w c) (base : Base) :=
  ∀ es : List Event, es.Perm (total w c) → ∀ (word : Result) (m : Memory) (z : Nat),
    es.foldl (update base word) m z =
      if base 2 ≤ z ∧ z < base 2+size w then word ((z-base 2)/4) ((z-base 2)%4) else m z

theorem frame {w c} (ok : Tested w c) (base : Base) : Frame w c base := by
  intro es perm word m z
  have checked (pc u) (hm : (pc,2,u) ∈ es) : u%4 = 0 ∧ u+4 ≤ size w := by
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hm)
    have v := limits ok (a := a) (pc := pc) (p := 2) (u := u) ⟨ha,he⟩
    simp only [Range,Nat.lt_irrefl,false_and,false_or,true_and] at v
    exact ⟨v.1,v.2.1⟩
  split
  · apply hit _ (fun pc u hm => (checked pc u hm).1)
    let u := (z-base 2)/4*4
    refine ⟨store w u,u,perm.mem_iff.mpr (coverage ok u (by unfold u; omega) ?_),?_⟩
    · unfold u; omega
    simp only [Touch,↓reduceIte,u]
    omega
  next outside =>
    apply miss
    rintro ⟨pc,u,h,t⟩
    have := checked pc u h
    simp only [Touch,↓reduceIte] at t
    omega

def Safe (w : Bool) (c : Array Inst) :=
  Finished w c ∧ Rendezvous.Safe (joint w c) ∧
  (∀ a pc p u, Present w c a pc p u → Range w a pc p u) ∧
  ∀ base, ABI w base → DRF w c base ∧ Frame w c base

theorem safe {w c} (ok : Tested w c) : Safe w c :=
  ⟨finish ok,progress w c,fun _ _ _ _ => limits ok,
   fun base abi => ⟨disjoint ok abi,frame ok base⟩⟩

#print axioms safe
end Hcu.Attention.DotGrid
