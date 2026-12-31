import Hcu.Check.GridScale

namespace Hcu.Contiguous.GridLDS
open Attention Raw Feed

-- One byte of a direct-to-LDS packet. Generation is not reduced mod 2
-- until the address is formed. All 32 KiB of a page are reachable.
structure Byte where
  gen : Nat
  wave : Nat
  panel : Nat
  lane : Nat
  off : Nat
  deriving DecidableEq, Repr

def Valid (n : Nat) (w : Byte) :=
  w.gen < n ∧ w.wave < 4 ∧ w.panel < 8 ∧ w.lane < 64 ∧ w.off < 16

def addr (w : Byte) :=
  32768*(w.gen%2) + packet w.wave w.panel w.lane + w.off

theorem page {n w} (ok : Valid n w) :
    32768*(w.gen%2) ≤ addr w ∧ addr w < 32768*(w.gen%2)+32768 := by
  unfold addr packet
  unfold Valid at ok
  omega

theorem collision {n u v} (hu : Valid n u) (hv : Valid n v) (eq : addr u = addr v) :
    (u.gen+2 ≤ v.gen ∨ v.gen+2 ≤ u.gen ∨ u = v) := by
  have parity : u.gen%2 = v.gen%2 := by
    have a := page hu
    have b := page hv
    omega
  by_cases same : u.gen = v.gen
  · right; right
    obtain ⟨_,wu,_,lu,bu⟩ := hu
    obtain ⟨_,wv,_,lv,bv⟩ := hv
    unfold addr at eq
    obtain ⟨w,p,l⟩ := disjoint _ u.panel _ _ v.panel _ wu wv lu lv (by omega) (by omega)
    rw [w,p,l] at eq
    have off : u.off = v.off := by omega
    cases u; cases v
    simp_all
  omega

structure Use where
  t : Nat
  r : Nat
  u : Nat
  byte : Nat
  deriving Repr, DecidableEq

def InRange (n : Nat) (x : Use) :=
  x.t < 512 ∧ x.r < 128 ∧ x.u < 64*n ∧ x.byte < 2

def half (x : Use) := x.u%64/32
def src (x : Use) : Byte :=
  let l := la x.t x.u
  let a := aSlot x.r
  ⟨x.u/64,l%4,a/2,origin l a (half x),8*(x.u%32/16)+2*(x.u%4)+x.byte⟩

def offset (x : Use) :=
  32768*(x.u/64%2) + ds (la x.t x.u) (aSlot x.r) (half x) +
    8*(x.u%32/16)+2*(x.u%4)+x.byte

theorem exactByte {n x} (ok : InRange n x) :
    Valid n (src x) ∧ addr (src x) = offset x ∧ offset x < 65536 := by
  have l : la x.t x.u < 64 := by unfold la; omega
  have a : aSlot x.r < 16 := by unfold aSlot; omega
  have h : half x < 2 := by unfold half; omega
  obtain ⟨w,p,q,e⟩ := matchDS _ _ _ l a h
  have v : Valid n (src x) := by
    unfold InRange at ok
    exact ⟨by simp only [src]; omega,w,p,q,by simp only [src]; omega⟩
  have same : addr (src x) = offset x := by
    simp only [src,addr,offset,e,Nat.add_assoc]
  refine ⟨v,same,?_⟩
  have bounds := page v
  omega

-- Ordinals count releases, starting just after entry barrier 229.
-- Issue and drain are different events. A VM write may happen before
-- or after the first rendezvous. LDS reads can complete out of order.
def put (w : Byte) := 2*w.gen
def release (w : Byte) := 2*w.gen+1
def phase (x : Use) := epoch (x.u/64) (half x)
def issuePC (w : Byte) := 482+2*w.panel
def readPC (x : Use) := dsPC (x.t/256) (x.u/64%2) (half x) (aSlot x.r)
def waitPC (x : Use) := 718+363*(x.t/256)+181*(x.u/64%2)+93*half x

structure Schedule (n : Nat) where
  fence : Nat → Nat
  stamp : Nat → Nat → Nat → Nat
  store : Byte → Nat
  sample : Use → Nat
  ordered : ∀ i j, i ≤ j → fence i ≤ fence j
  vm : ∀ w, Valid n w →
    fence (put w) ≤ stamp (8+w.wave) (put w) (issuePC w) ∧
    stamp (8+w.wave) (put w) (issuePC w) ≤ store w ∧
    store w ≤ stamp (8+w.wave) (release w) 511 ∧
    stamp (8+w.wave) (release w) 511 < fence (release w+1)
  lg : ∀ x, InRange n x →
    fence (phase x) ≤ stamp (x.t/64) (phase x) (readPC x) ∧
    stamp (x.t/64) (phase x) (readPC x) ≤ sample x ∧
    sample x ≤ stamp (x.t/64) (phase x) (waitPC x) ∧
    stamp (x.t/64) (phase x) (waitPC x) < fence (phase x+1)

variable {n : Nat} {x : Use} {w v : Byte}

theorem within (ok : InRange n x) :
    readPC x < waitPC x ∧ waitPC x < 1600 ∧ phase x+1 ≤ 2*n+2 := by
  unfold InRange at ok
  have h : half x < 2 := by unfold half; omega
  have a : aSlot x.r < 16 := by unfold aSlot; omega
  simp only [readPC,waitPC,phase,epoch,dsPC]
  split <;> omega

-- Existence of schedules rules out contradictory timing premises.
def serial (n : Nat) : Schedule n where
  fence := fun p => p*2048
  stamp := fun _ p pc => p*2048+pc
  store := fun w => put w*2048+issuePC w
  sample := fun x => phase x*2048+readPC x
  ordered := by intros; omega
  vm := by
    intro w hw
    unfold Valid at hw
    unfold put release issuePC
    omega
  lg := by
    intro x hx
    have ord := within hx
    omega

theorem writers (s : Schedule n) (hw : Valid n w) (hv : Valid n v)
    (lt : w.gen+2 ≤ v.gen) : s.store w < s.store v := by
  have a := s.vm w hw
  have b := s.vm v hv
  have order := s.ordered (release w+1) (put v) (by unfold release put; omega)
  omega

def LastAt (s : Schedule n) (x : Use) (time : Nat) (w : Byte) :=
  Valid n w ∧ addr w = offset x ∧ s.store w < time ∧
  ∀ v, Valid n v → addr v = offset x → s.store v < time →
    v = w ∨ s.store v < s.store w

def Last (s : Schedule n) (x : Use) (w : Byte) := LastAt s x (s.sample x) w

theorem latest (s : Schedule n) (ok : InRange n x) : Last s x (src x) := by
  obtain ⟨v,eq,_⟩ := exactByte ok
  have a := s.vm _ v
  have b := s.lg _ ok
  have order := s.ordered (release (src x)+1) (phase x) (by
    unfold release phase epoch src; dsimp; omega)
  refine ⟨v,eq,by omega,?_⟩
  intro other valid same early
  rcases collision valid v (same.trans eq.symm) with less|more|same'
  · exact .inr (writers s valid v less)
  · have lo := s.vm _ valid
    have after := s.ordered (phase x+1) (put other) (by
      have h : half x < 2 := by unfold half; omega
      unfold phase epoch put
      simp only [src] at more
      omega)
    omega
  exact .inl same'

theorem forced (s : Schedule n) (ok : InRange n x) (seen : Last s x w) : w = src x := by
  have a := latest s ok
  rcases a.2.2.2 _ seen.1 seen.2.1 seen.2.2.1 with eq|lt
  · exact eq
  rcases seen.2.2.2 _ a.1 a.2.1 a.2.2.1 with eq|lt'
  · exact eq.symm
  omega

#print axioms serial
#print axioms latest
#print axioms forced

-- The store event carries its own global source from the executed
-- producer, independently of the logical output coordinate.
def globalByte (f : Entry.File) (p : Byte) : Option Nat := do
  let base ← Entry.pair f 44
  let ld ← Entry.rd f 36
  return base+128*p.gen+aOffset ld p.wave p.panel p.lane+p.off

def globalRead (c : Code) (g : Sync.Graph) (ext : Bool) (m b : Nat)
    (rows : Nat → Nat) (p : Byte) : Option Nat := do
  let f ← (Entry.runWith c g ext m b (8+p.wave) (Entry.memory m rows)).toOption
  globalByte f p

theorem firstAddr {p z t r u pos pa pb}
    (read : Entry.fetch p z t r u = some (pa,pb)) :
    globalByte p (src ⟨t,r,u,pos⟩) = some (pa+pos) := by
  unfold Entry.fetch at read
  cases a : Entry.pair p 44 <;> simp only [a,Option.bind_eq_bind,Option.bind_none,
    Option.bind_some] at read
  · contradiction
  cases b : Entry.pair z 48 <;> simp only [b,Option.bind_none,Option.bind_some] at read
  · contradiction
  cases ld : Entry.rd p 36 <;> simp only [ld,Option.bind_none,Option.bind_some] at read
  · contradiction
  cases lb' : Entry.rd z 38 <;> simp only [lb',Option.bind_none,Option.bind_some] at read
  · contradiction
  cases s : Entry.rd z 74 <;> simp only [s,Option.bind_none,Option.bind_some] at read
  · contradiction
  simp only [addresses,packetAddr,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  rw [← read.1]
  simp only [globalByte,src,a,ld,half,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Nat.add_sub_cancel,Nat.add_assoc]

def Delivery (c : Code) :=
  ∃ g, Entry.graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ ext i j (rows : Nat → Nat),
    i < 256*m → j < 4096 → rows (i/256*256) < 4 →
    ∀ u byte, u < 4096 → byte < 2 →
      let (b,t,r) := Dispatch.writer m i j
      let q := Use.mk t r u byte
      ∀ s : Schedule 64, (∃ w, Last s q w) ∧
        ∀ w, Last s q w →
          globalRead c g ext m b rows w =
            some (Entry.sourceA (rows (i/256*256)) j (logical u)+byte)

theorem delivery {c} (entry : Entry.Reading c) : Delivery c := by
  obtain ⟨g,hg,each⟩ := entry
  refine ⟨g,hg,?_⟩
  intro m hm ext i j rows hi hj he u byte hu hb
  dsimp only [Dispatch.writer]
  obtain ⟨table,cell⟩ := each m hm ext i j rows hi hj he
  obtain ⟨_,_,_,_,_,_,all⟩ := cell
  obtain ⟨p,hp,_,read,_⟩ := all u hu
  obtain ⟨ht,hr,_⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  let t := Interior.owner (i%256) (j%256)
  let r := Interior.source (i%256) (j%256)
  have range : InRange 64 ⟨t,r,u,byte⟩ := ⟨ht,hr,hu,hb⟩
  obtain ⟨p',run,pre,_⟩ := table (Entry.supply t u) (by unfold Entry.supply; omega)
  obtain rfl := Entry.unique hp pre
  intro s
  refine ⟨⟨_,latest s range⟩,?_⟩
  intro w prior
  obtain rfl := forced s range prior
  change (do
    let f ← (Entry.runWith c g ext m (Dispatch.block m (i/256) (j/256)) (Entry.supply t u)
      (Entry.memory m rows)).toOption
    globalByte f (src ⟨t,r,u,byte⟩)) = _
  rw [run]
  exact firstAddr read

#print axioms delivery

def events (c : Code) (n w : Nat) : List LdsPoint :=
  ((play c w n).toOption.getD {}).lds.toList

variable {c : Code}

theorem visits (ok : Checked c n) {i} (hi : i < 12) :
    events c n i = points i n := by
  by_cases cons : i < 8 <;>
    simp [events,ok.2.2.2.1 i hi,expected,cons,producer,consumer,points]

def Produced (c : Code) (n : Nat) (w : Byte) :=
  (put w,issuePC w) ∈ events c n (8+w.wave) ∧
  (release w,511) ∈ events c n (8+w.wave)

def Consumed (c : Code) (n : Nat) (x : Use) :=
  (phase x,readPC x) ∈ events c n (x.t/64) ∧
  (phase x,waitPC x) ∈ events c n (x.t/64)

theorem produced (ok : Checked c n) (hw : Valid n w) : Produced c n w := by
  obtain ⟨g,b,a,_,_⟩ := hw
  unfold Produced
  rw [visits ok (by omega),points,ite_eq_right (by omega)]
  constructor <;> refine List.mem_flatMap.mpr ⟨w.gen,List.mem_range.mpr g,?_⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨w.panel,List.mem_range.mpr a,rfl⟩))
  exact List.mem_append.mpr (.inr (.head _))

theorem consumed (ok : Checked c n) (hx : InRange n x) : Consumed c n x := by
  obtain ⟨b,_,g,_⟩ := hx
  have h : half x < 2 := by unfold half; omega
  have a : aSlot x.r < 16 := by unfold aSlot; omega
  unfold Consumed
  rw [visits ok (by omega),points,ite_eq_left (by omega)]
  constructor <;>
    refine List.mem_flatMap.mpr ⟨x.u/64,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨half x,List.mem_range.mpr h,?_⟩⟩
  · refine List.mem_append.mpr (.inl (List.mem_map.mpr ⟨aSlot x.r,List.mem_range.mpr a,?_⟩))
    simp only [readPC,phase,epoch,dsPC,Nat.div_div_eq_div_mul]
  refine List.mem_append.mpr (.inr ?_)
  simp only [phase,epoch,waitPC,Nat.div_div_eq_div_mul,List.mem_singleton,Prod.mk.injEq]
  exact ⟨trivial,by omega⟩

def Certified (c : Code) (n : Nat) :=
  (∀ w, Valid n w → Produced c n w) ∧
  (∀ x, InRange n x → Consumed c n x ∧ offset x < 65536 ∧
    ∀ s : Schedule n, ∃ w, Produced c n w ∧ Last s x w ∧ ∀ v, Last s x v → v = w) ∧
  (∀ s : Schedule n, ∀ w v, Valid n w → Valid n v → addr w = addr v →
    w = v ∨ s.store w < s.store v ∨ s.store v < s.store w)

theorem certify (ok : Checked c n) : Certified c n := by
  refine ⟨fun _ => produced ok,?_,?_⟩
  · intro x hx
    obtain ⟨valid,_,bound⟩ := exactByte hx
    exact ⟨consumed ok hx,bound,fun s => ⟨_,produced ok valid,latest s hx,fun _ => forced s hx⟩⟩
  intro s a b ha hb eq
  rcases collision ha hb eq with ab|ba|same
  · exact .inr (.inl (writers s ha hb ab))
  · exact .inr (.inr (writers s hb ha ba))
  exact .inl same

#print axioms certify

-- Relax just the requirement that this load sample before its drain.
-- A gen-0 read issued in phase 3 can then see gen 2 before the next
-- lgkmcnt(0) in phase 4. This is a countermodel for the ordering
-- argument, not a prediction of how hardware schedules a mutated image.
def early : Use := ⟨0,0,32,0⟩
def reused : Use := ⟨0,0,160,0⟩
def lateTime := 4*2048+483

theorem delayed :
    InRange 3 early ∧ InRange 3 reused ∧
    (serial 3).sample early < lateTime ∧ lateTime < (serial 3).stamp 0 4 899 ∧
    Last (serial 3) early (src early) ∧
    LastAt (serial 3) early lateTime (src reused) ∧ src early ≠ src reused := by
  have hw : Valid 3 (src reused) := by unfold Valid; decide
  have hx : InRange 3 early := by unfold InRange; decide
  refine ⟨hx,by unfold InRange; decide,by decide,by decide,latest _ hx,
    ⟨hw,by decide,by decide,?_⟩,by decide⟩
  intro v hv eq _
  rcases collision hv hw (eq.trans (by decide)) with ab|ba|same
  · exact .inr (writers _ hv hw ab)
  · have : (src reused).gen = 2 := rfl
    unfold Valid at hv
    omega
  exact .inl same

-- Replace each drain with a same-width nop. Require the interpreter
-- to reach endpgm, keep all issues, and lose exactly the targeted PC.
def missing (c : Code) (w pc : Nat) : Bool :=
  let before := events c 2 w
  let after := events (c.setIfInBounds pc 0xbf800000) 2 w
  before == points w 2 && !after.isEmpty && after != before &&
    after == before.filter (fun e => e.2 != pc)

def rejects (c : Code) :=
  missing c 8 511 && [718,811,899,992].all (missing c 0) &&
    [1081,1174,1262,1355].all (missing c 4)

#print axioms delayed
end Hcu.Contiguous.GridLDS
