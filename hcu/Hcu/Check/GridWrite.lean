import Hcu.Check.GridProducer

namespace Hcu.Contiguous.GridWrite
open Attention Raw
open Entry (rd scalar put both output)
open Interior (pc desc voff)

-- Descriptor creation is separated from the VGPR computation. The
-- three instructions after the second VGPR setup advance s[12:13].
structure Dest where
  base : Nat
  limit : Nat
  format : Nat
  deriving DecidableEq, Repr

def read (f : Entry.File) : Option Dest := do
  return ⟨← Entry.pair f 12,← rd f 14,← rd f 15⟩

def scalarPart (c : Code) (m y : Nat) : Option (Dest × Dest) := do
  let mut f := both {} 24 output
  f := both (put (put f 3 y) 4 0) 26 output
  for r in [32,34] do
    f := put (put f r 4096) (r+1) (1048576*m)
  for i in [521:550] do
    f ← scalar f false 0 (← c[i]?)
  let before ← read f
  for i in [2505:2508] do
    f ← scalar f false 0 (← c[i]?)
  return (before,← read f)

def buffers (c : Code) (f : Entry.File) : Option (Dest × Dest) := do
  let m := (← rd f 21)/256
  guard ((← Entry.pair f 24) == output && (← Entry.pair f 26) == output &&
    (← rd f 4) == 0 && (← rd f 32) == 4096 && (← rd f 34) == 4096 &&
    (← rd f 33) == 1048576*m && (← rd f 35) == 1048576*m)
  scalarPart c m (← rd f 3)

def model (y h : Nat) : Dest :=
  ⟨output + 2097152*y + 131072*h,4294967294,0x20000⟩

def init (x t : Nat) : ALU.File :=
  let f : ALU.File := Array.replicate 512 none
  let f := (f.set! 502 (some (ALU.val t))).set! 2 (some (ALU.val x))
  (f.set! 32 (some (ALU.val 4096))).set! 34 (some (ALU.val 4096))

def get (f : ALU.File) (r lit : Nat) : Option Nat := do
  (← ALU.src f r lit).const

def step (f : ALU.File) (word : Nat) : Option ALU.File := do
  let lo := word%radix
  let hi := word/radix-1
  let op := lo/65536
  let d := op%128
  if op-d == 0xbe80 && lo/256%256 == 0 then
    guard ((word ≥ radix) == (lo%256 == 255))
    let a ← get f (lo%256) hi
    return f.set! d (some (ALU.val a))
  if op-d == 0x9200 then
    guard ((word ≥ radix) == (lo%256 == 255 || lo/256%256 == 255))
    let a ← get f (lo%256) hi
    let b ← get f (lo/256%256) hi
    return f.set! d (some (ALU.val ((a*b)%radix)))
  if lo/256 == 0xd28500 || lo/256 == 0xd1196a then
    guard (word ≥ radix && hi < 2^18)
    let a ← get f (hi%512) 0
    let b ← get f (hi/512%512) 0
    let v := if lo/256 == 0xd28500 then a*b else a+b
    return f.set! (256+lo%256) (some (ALU.val (v%radix)))
  ALU.step f word

-- Record the actual PC, data VGPR and byte offset in issue order.
-- PCs 2365 and 2366 overwrite s56 and v129 with a dead row computation.
-- Kill both, so any dependency on those values invalidates the slice.
abbrev Store := Nat × Nat × Nat

def vector (c : Code) (x t : Nat) : Option (Array Store) := do
  let mut f := init x t
  let mut stores := #[]
  for i in [2341:2632] do
    let row ← c[i]?
    if 2505 ≤ i && i ≤ 2507 then continue
    if i == 2365 then
      guard (row == two 0x923803ff 256)
      f := f.set! 56 none
    else if i == 2366 then
      guard (row == 0x33030238)
      f := f.set! (256+129) none
    else if row%radix == 0xe0681000 then
      let hi := row/radix-1
      guard (hi/65536 == 0x8003)
      let delta ← get f (256+hi%256) 0
      stores := stores.push (i,hi/256%256,delta)
    else
      f ← step f row
  return stores

def check (c : Code) :=
  (Entry.heights.all fun m => (List.range m).all fun y =>
    scalarPart c m y == some (model y 0,model y 1)) &&
  (List.range 16).all fun x => (List.range 512).all fun t =>
    (vector c x t).any fun stores => stores.size == 128 &&
      (List.range 128).all fun r => stores[r]? == some (pc r,r,voff x 4096 t r)

def store (c : Code) (f : Entry.File) (t r : Nat) : Option (Nat × Nat × Nat) := do
  let (before,after) ← buffers c f
  let stores ← vector c (← rd f 2) t
  let (i,reg,delta) ← stores[r]?
  let d := if i < 2505 then before else after
  guard (d.format == 0x20000 && delta+2 ≤ d.limit && d.base+delta+2 ≤ 2^48)
  return (i,reg,d.base+delta)

def issued (c : Code) (graph : Sync.Graph) (ext : Bool) (m b : Nat) (rows : Nat → Nat)
    (t r : Nat) := do
  let f ← (Entry.runWith c graph ext m b (t/64) (Entry.memory m rows)).toOption
  store c f t r

variable {c : Code} {m b w t r e : Nat} {f : Entry.File}

theorem fields (ok : check c = true) (hm : m ∈ Entry.heights) (hb : b < 16*m)
    (entry : Entry.inspect f m b w e = true) :
    let y := Dispatch.y m b
    buffers c f = some (model y 0,model y 1) ∧ rd f 2 = some (Dispatch.x m b) := by
  have scalar := (Bool.and_eq_true _ _ |>.mp ok).1
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at scalar
  simp only [Entry.inspect,Bool.and_eq_true,List.all_cons,beq_iff_eq] at entry
  have p : Entry.pair f 24 = some output := by grind
  have q : Entry.pair f 26 = some output := by grind
  have a : rd f 32 = some 4096 := by grind
  have z : rd f 34 = some 4096 := by grind
  have u : rd f 33 = some (1048576*m) := by grind
  have v : rd f 35 = some (1048576*m) := by grind
  have n : rd f 21 = some (256*m) := by grind
  have y : rd f 3 = some (Dispatch.y m b) := by grind
  have zero : rd f 4 = some 0 := by grind
  refine ⟨?_,by grind⟩
  simp [buffers,p,q,a,z,u,v,n,y,zero,Nat.mul_div_cancel_left _ (by decide : 0 < 256),
    guard,scalar m hm _ (Dispatch.valid hb).2.1]

theorem executed (ok : check c = true) (hm : m ∈ Entry.heights) (hb : b < 16*m)
    (entry : Entry.inspect f m b w e = true) (ht : t < 512) (hr : r < 128) :
    store c f t r = some (pc r,r,Dispatch.addr output 4096 m b t r) := by
  obtain ⟨buf,x⟩ := fields ok hm hb entry
  obtain ⟨hx,hy,_⟩ := Dispatch.valid hb
  have all := (Bool.and_eq_true _ _ |>.mp ok).2
  simp only [List.all_eq_true,List.mem_range,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨stores,run,_,lookup⟩ := all _ hx _ ht
  have limit := Interior.limits (Dispatch.x m b) 4096 t r (by omega) (by decide) ht hr
  have small := (Entry.bounds hm).2
  have cut : pc r < 2505 ↔ r < 64 := by unfold pc; omega
  simp only [store,buf,x,run,lookup r hr,Option.bind_eq_bind,Option.bind_some,cut]
  unfold Dispatch.addr Interior.location desc
  have out : output = 12884901888 := rfl
  split <;> simp [model,guard,limit] <;> split <;> (try simp) <;> omega

#print axioms executed

open Dispatch (atCell addr writer)

def location (c : Code) (graph : Sync.Graph) (ext : Bool) (m : Nat)
    (rows : Nat → Nat) (i j : Nat) :=
  let (b,t,r) := writer m i j
  issued c graph ext m b rows t r

def Cell (c : Code) (graph : Sync.Graph) (ext : Bool) (m : Nat)
    (rows : Nat → Nat) (i j : Nat) :=
  let r := Interior.source (i%256) (j%256)
  location c graph ext m rows i j = some (pc r,r,atCell output 4096 i j)

def Run (c : Code) (graph : Sync.Graph) (ext : Bool) (m : Nat)
    (rows : Nat → Nat) (b t r p : Nat) :=
  b < 16*m ∧ t < 512 ∧ r < 128 ∧
    issued c graph ext m b rows t r = some (pc r,r,p)

def Total (c : Code) (graph : Sync.Graph) (ext : Bool) (m : Nat) (rows : Nat → Nat) :=
  (∀ b t r, b < 16*m → t < 512 → r < 128 →
    Run c graph ext m rows b t r (addr output 4096 m b t r)) ∧
  (∀ b t r p, Run c graph ext m rows b t r p →
    output ≤ p ∧ p+2 ≤ output+2*(256*m*4096)) ∧
  (∀ i j, i < 256*m → j < 4096 →
    let (b,t,r) := writer m i j
    Run c graph ext m rows b t r (atCell output 4096 i j)) ∧
  ∀ b t r p z u v q, Run c graph ext m rows b t r p → Run c graph ext m rows z u v q →
    p < q+2 → q < p+2 → b = z ∧ t = u ∧ r = v

def Certified (c : Code) :=
  ∃ graph, Entry.graph c = some graph ∧ ∀ m, m ∈ Entry.heights → ∀ ext rows,
    (∀ i j, i < 256*m → j < 4096 → (rows : Nat → Nat) (i/256*256) < 4 →
      Cell c graph ext m rows i j) ∧
    ((∀ y, y < m → rows (y*256) < 4) → Total c graph ext m rows)

theorem total {graph ext rows}
    (events : ∀ b t r, b < 16*m → t < 512 → r < 128 →
      Run c graph ext m rows b t r (addr output 4096 m b t r)) :
    Total c graph ext m rows := by
  have real (b t r p) (h : Run c graph ext m rows b t r p) :
      p = addr output 4096 m b t r := by
    obtain ⟨hb,ht,hr,s⟩ := h
    have eq := (events b t r hb ht hr).2.2.2
    exact congrArg (fun x => x.2.2) (Option.some.inj (s.symm.trans eq))
  refine ⟨events,?_,?_,?_⟩
  · intro b t r p h
    obtain ⟨i,j,_,_,whereAt,lim⟩ := Dispatch.inside output 4096 (by decide) h.1 h.2.1 h.2.2.1
    rw [real _ _ _ _ h]
    exact ⟨by rw [whereAt,atCell]; omega,lim⟩
  · intro i j hi hj
    obtain ⟨hb,ht,hr,loc⟩ := Dispatch.writes output 4096 hi hj
    dsimp only [writer]
    rw [← loc]
    exact events _ _ _ hb ht hr
  intro b t r p z u v q left right a d
  rw [real _ _ _ _ left,real _ _ _ _ right] at a d
  exact Dispatch.raceFree (by decide) left.1 right.1 left.2.1 left.2.2.1 right.2.1 right.2.2.1 a d

theorem certify (ok : check c = true) (entry : Entry.Reading c) : Certified c := by
  obtain ⟨graph,hg,all⟩ := entry
  refine ⟨graph,hg,?_⟩
  intro m hm ext rows
  have per (i j t r : Nat) (hi : i < 256*m) (hj : j < 4096) (he : rows (i/256*256) < 4)
      (ht : t < 512) (hr : r < 128) :
      let b := Dispatch.block m (i/256) (j/256)
      issued c graph ext m b rows t r = some (pc r,r,addr output 4096 m b t r) := by
    obtain ⟨f,run,pre,_⟩ := (all m hm ext i j rows hi hj he).1 (t/64) (by omega)
    have hb := (Dispatch.onto (m:=m) (i:=i/256) (j:=j/256) (by omega) (by omega)).1
    simp only [issued,run,Except.toOption,Option.bind_eq_bind,Option.bind_some]
    exact executed ok hm hb pre.2 ht hr
  constructor
  · intro i j hi hj he
    obtain ⟨_,ht,hr,loc⟩ := Dispatch.writes output 4096 hi hj
    unfold Cell location
    dsimp only [writer]
    rw [per i j _ _ hi hj he ht hr,loc]
  intro heads
  apply total
  intro b t r hb ht hr
  refine ⟨hb,ht,hr,?_⟩
  obtain ⟨hx,hy,back⟩ := Dispatch.valid hb
  have h := per (Dispatch.y m b*256) (Dispatch.x m b*256) t r (by omega) (by omega)
    (by rw [Nat.mul_div_cancel _ (by decide : 0 < 256)]; exact heads _ hy) ht hr
  simpa only [Nat.mul_div_cancel _ (by decide : 0 < 256),back] using h

#print axioms certify

-- Equal-width edits retain both store PCs and source registers. The
-- vector edit removes only the first column advance of v134. The
-- scalar edit keeps s[12:13] on the first half of the output.
def seed : Entry.File :=
  let f := both (both {} 24 output) 26 output
  let f := put (put (put (put f 2 0) 3 0) 4 0) 21 256
  put (put (put (put f 32 4096) 33 1048576) 34 4096) 35 1048576

def noRow (c : Code) := c.setIfInBounds 2506 0xbf800000
def noCol (c : Code) := c.setIfInBounds 2378 (c[2378]?.getD 0 ^^^ 2^46)
def changed (c : Code) :=
  store c seed 0 0 == some (2374,0,output) &&
  store c seed 0 4 == some (2382,4,output+32) &&
  store c seed 0 64 == some (2508,64,output+131072) &&
  store (noRow c) seed 0 0 == some (2374,0,output) &&
  store (noRow c) seed 0 64 == some (2508,64,output) &&
  store (noCol c) seed 0 0 == some (2374,0,output) &&
  store (noCol c) seed 0 4 == some (2382,4,output) &&
  store (noCol c) seed 0 5 == some (2383,5,output+32768+32)

def Aliased (c : Code) :=
  store c seed 0 0 = some (2374,0,output) ∧
  store c seed 0 4 = some (2382,4,output+32) ∧
  store c seed 0 64 = some (2508,64,output+131072) ∧
  store (noRow c) seed 0 0 = some (2374,0,output) ∧
  store (noRow c) seed 0 64 = some (2508,64,output) ∧
  store (noCol c) seed 0 0 = some (2374,0,output) ∧
  store (noCol c) seed 0 4 = some (2382,4,output) ∧
  store (noCol c) seed 0 5 = some (2383,5,output+32768+32)

theorem aliased (ok : changed c = true) : Aliased c := by
  simpa only [changed,Bool.and_eq_true,beq_iff_eq,and_assoc,Aliased] using ok

#print axioms aliased
end Hcu.Contiguous.GridWrite
