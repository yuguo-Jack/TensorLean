import Hcu.Check.GridLDS

namespace Hcu.Contiguous.GridRegs
open Attention Raw Port Feed GridLDS
set_option maxHeartbeats 800000

def aAt (g h a : Nat) := size g + 81*h + a + (if h = 1 ∧ a ≥ 8 then 4 else 0)
def bAt (g s : Nat) := if g = 0 then s else size (g-1)+89+s
def lgAt (g h : Nat) := size g + 16 + 85*h
def vmAt (g : Nat) := size g - 1
def atMac (g h j : Nat) := size g + 17 + 85*h + j

variable {g h a s j n q : Nat}


theorem cycleAt (g i : Nat) (hi : i < 167) :
    event (size g+i) = cycle g i := by
  unfold event
  split
  · unfold size at *; omega
  split
  · unfold size at *; omega
  congr 1 <;> unfold size <;> omega

theorem rank (g : Nat) (hh : h < 2) (ha : a < 16) (hs : s < 4) (hj : j < 64) :
    event (aAt g h a) = .ds g h a ∧ event (lgAt g h) = .lg ∧
    event (bAt g s) = .load g s ∧ event (vmAt g) = .vm ∧
    event (atMac g h j) = .use g h j := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [aAt,Nat.add_assoc]
    rw [cycleAt _ _ (by split <;> omega)]
    unfold cycle
    split <;> (repeat' first | omega | split) <;> congr 1 <;> omega
  · simp only [lgAt,Nat.add_assoc]
    rw [cycleAt _ _ (by omega)]
    rcases (by omega : h = 0 ∨ h = 1) with rfl|rfl <;> rfl
  · cases g with
    | zero => simp [bAt,event,hs]
    | succ k =>
      have eq : bAt (k+1) s = size k + (89+s) := by simp [bAt,Nat.add_assoc]
      rw [eq,cycleAt _ _ (by omega)]
      simp only [cycle]
      repeat' first | omega | split
      congr 1 <;> omega
  · cases g with
    | zero => rfl
    | succ k =>
      have eq : vmAt (k+1) = size k + 166 := by unfold vmAt size; omega
      rw [eq,cycleAt _ _ (by decide)]
      rfl
  simp only [atMac,Nat.add_assoc]
  rw [cycleAt _ _ (by omega)]
  unfold cycle
  repeat' first | omega | split
  all_goals congr 1 <;> omega

-- Input packets are non-overlapping groups of four VGPRs. MMAC
-- destinations lie in v0..v127, disjoint from both sets of packets.
def packetID : Op → Option Nat
  | .ds _ _ a => some a
  | .load g s => some (16+4*(g%2)+s)
  | _ => none

theorem inverseWrite {p : Nat} (hit : packetID (event q) = some p) :
    (∃ g h a, h < 2 ∧ a < 16 ∧ q = aAt g h a ∧ p = a) ∨
    (∃ g s, s < 4 ∧ q = bAt g s ∧ p = 16+4*(g%2)+s) := by
  unfold event at hit
  split at hit
  · exact .inr ⟨0,q,by omega,rfl,(Option.some.inj hit).symm⟩
  split at hit
  · contradiction
  let k := (q-5)/167
  let i := (q-5)%167
  have pos : q = size k + i := by unfold size k i; omega
  change packetID (cycle k i) = some p at hit
  unfold cycle at hit
  split at hit
  · exact .inl ⟨k,0,i,by decide,by omega,by simp [aAt,pos],(Option.some.inj hit).symm⟩
  split at hit
  · contradiction
  split at hit
  · contradiction
  split at hit
  · exact .inl ⟨k,1,i-81,by decide,by omega,
      by unfold aAt; split <;> omega,(Option.some.inj hit).symm⟩
  split at hit
  · exact .inr ⟨k+1,i-89,by omega,by simp [bAt]; omega,(Option.some.inj hit).symm⟩
  split at hit
  · exact .inl ⟨k,1,i-85,by decide,by omega,
      by unfold aAt; split <;> omega,(Option.some.inj hit).symm⟩
  split at hit
  · contradiction
  split at hit <;> contradiction

theorem intactA (hh : h < 2) (ha : a < 16) (hj : j < 64)
    (lo : aAt g h a < q) (hi : q < atMac g h j) :
    packetID (event q) ≠ some a := by
  intro eq
  rcases inverseWrite eq with ⟨k,l,z,hl,hz,atq,rfl⟩|⟨k,s,hs,_,e⟩
  · simp only [aAt,size,atMac] at lo hi atq
    rcases (by omega : k < g ∨ k = g ∨ g < k) with lt|rfl|gt
    · split at lo <;> split at atq <;> omega
    · by_cases same : l = h
      · subst l; omega
      split at lo <;> split at atq <;> omega
    split at lo <;> split at atq <;> omega
  omega

theorem intactB (hh : h < 2) (hs : s < 4) (hj : j < 64)
    (lo : bAt g s < q) (hi : q < atMac g h j) :
    packetID (event q) ≠ some (16+4*(g%2)+s) := by
  intro eq
  rcases inverseWrite eq with ⟨_,_,_,_,_,_,_⟩|⟨k,z,hz,atq,e⟩
  · omega
  have parity : g%2 = k%2 := by omega
  have : s = z := by omega
  simp only [bAt,size,atMac] at lo hi atq
  split at lo <;> split at atq <;> omega

-- Completion is the first cut after which a packet is visible. Different
-- packets may complete in arbitrary order up to the matching drain.
def drain (p : Nat) : Op := if p < 16 then .lg else .vm
structure Completion (n : Nat) where
  done : Nat → Nat
  starts : ∀ q, q ≤ done q
  waits : ∀ q p k, packetID (event q) = some p →
    q < k → k < size n → event k = drain p → done q ≤ k

def eager (n : Nat) : Completion n where
  done := id
  starts := fun _ => Nat.le_refl _
  waits := fun _ _ _ _ lt _ _ => Nat.le_of_lt lt

def Visible (clock : Completion n) (read p q : Nat) :=
  packetID (event q) = some p ∧ clock.done q < read ∧
  ∀ k, packetID (event k) = some p → clock.done k < read →
    k = q ∨ clock.done k < clock.done q

theorem beforeA (clock : Completion n) (hg : g < n) (hh : h < 2)
    (ha : a < 16) : clock.done (aAt g h a) ≤ lgAt g h := by
  obtain ⟨ds,lg,_⟩ := rank g hh ha (by decide : 0 < 4) (by decide : 0 < 64)
  apply clock.waits _ a
  · rw [ds]; rfl
  · unfold aAt lgAt; split <;> omega
  · unfold lgAt size; omega
  simp only [drain,ite_eq_left ha,lg]

theorem beforeB (clock : Completion n) (hg : g ≤ n) (hs : s < 4) :
    clock.done (bAt g s) ≤ vmAt g := by
  obtain ⟨_,_,b,vm,_⟩ := rank g (by decide : 0 < 2) (by decide : 0 < 16) hs (by decide : 0 < 64)
  apply clock.waits _ (16+4*(g%2)+s)
  · rw [b]; rfl
  · unfold bAt vmAt size; split <;> omega
  · unfold vmAt size; omega
  simp only [drain,ite_eq_right (by omega : ¬16+4*(g%2)+s < 16),vm]

theorem visibleA (clock : Completion n) (hg : g < n) (hh : h < 2)
    (ha : a < 16) (hj : j < 64) :
    Visible clock (atMac g h j) a (aAt g h a) := by
  have done := beforeA clock hg hh ha
  have issue := clock.starts (aAt g h a)
  refine ⟨?_,by unfold atMac; unfold lgAt at done; omega,?_⟩
  · rw [(rank g hh ha (by decide : 0 < 4) hj).1]; rfl
  intro k hk late
  have earlier : k ≤ aAt g h a := by
    have time := clock.starts k
    exact Nat.le_of_not_gt fun gt => intactA hh ha hj gt (by omega) hk
  by_cases same : k = aAt g h a
  · exact .inl same
  right
  rcases inverseWrite hk with ⟨old,l,z,hl,hz,eq,rfl⟩|⟨_,_,_,_,e⟩
  · have previous : old < g ∨ (old = g ∧ l < h) := by
      by_cases e : old = g ∧ l = h
      · obtain ⟨rfl,rfl⟩ := e
        contradiction
      simp only [aAt,size] at eq earlier
      split at eq <;> split at earlier <;> omega
    rw [eq]
    apply Nat.lt_of_le_of_lt (beforeA clock (by omega) hl hz)
    apply Nat.lt_of_lt_of_le _ issue
    unfold lgAt aAt size
    split <;> omega
  omega

theorem visibleB (clock : Completion n) (hg : g < n) (hh : h < 2)
    (hs : s < 4) (hj : j < 64) :
    Visible clock (atMac g h j) (16+4*(g%2)+s) (bAt g s) := by
  have done := beforeB clock (Nat.le_of_lt hg) hs
  have issue := clock.starts (bAt g s)
  refine ⟨?_,by unfold atMac size; unfold vmAt size at done; omega,?_⟩
  · rw [(rank g hh (by decide : 0 < 16) hs hj).2.2.1]; rfl
  intro k hk late
  have earlier : k ≤ bAt g s := by
    have time := clock.starts k
    exact Nat.le_of_not_gt fun gt => intactB hh hs hj gt (by omega) hk
  by_cases same : k = bAt g s
  · exact .inl same
  right
  rcases inverseWrite hk with ⟨_,_,_,_,_,_,_⟩|⟨old,z,hz,eq,e⟩
  · omega
  have previous : old < g := by
    simp only [bAt,size] at eq earlier same
    split at eq <;> split at earlier <;> split at same <;> omega
  rw [eq]
  apply Nat.lt_of_le_of_lt (beforeB clock (by omega) hz)
  apply Nat.lt_of_lt_of_le _ issue
  unfold vmAt bAt size
  split <;> omega

#print axioms visibleA
#print axioms visibleB

theorem only {clock : Completion n} {r p i k : Nat}
    (seen : Visible clock r p i) (got : Visible clock r p k) : k = i := by
  rcases seen.2.2 k got.1 got.2.1 with same|lt
  · exact same
  rcases got.2.2 i seen.1 seen.2.1 with same|lt'
  · exact same.symm
  omega

-- A single K16 instruction updates four accumulator components for
-- each lane. Each source VGPR pair holds four BF16 elements per lane.
def slot (x : Use) := x.r/4+32*(x.u%32/16)
def macAt (x : Use) := atMac (x.u/64) (half x) (slot x)
def packetOf (reg : Nat) := (reg-128)/4
def pos (x : Use) (reg : Nat) := 4*(reg%4)+2*(x.u%4)+x.byte
def selA (x : Use) := aReg (slot x)
def selB (x : Use) := bReg (x.u/64) (half x) (slot x)

def Ready (n : Nat) (x : Use) :=
  let g := x.u/64
  let a := aSlot x.r
  let b := bSlot x.r x.u
  let h := half x
  event (macAt x) = .use g h (slot x) ∧
  acc (slot x)+x.r%4 = x.r ∧ macAt x < size n ∧
  event (aAt g h a) = .ds g h a ∧ event (bAt g b) = .load g b ∧
  event (lgAt g h) = .lg ∧ event (vmAt g) = .vm ∧
  pos x (selA x) = 8*(x.u%32/16)+2*(x.u%4)+x.byte ∧
  pos x (selB x) = 8*(x.u%32/16)+2*(x.u%4)+x.byte ∧
  ∀ clock : Completion n,
    Visible clock (macAt x) (packetOf (selA x)) (aAt g h a) ∧
    Visible clock (macAt x) (packetOf (selB x)) (bAt g b)

theorem ready {x : Use} (hx : InRange n x) : Ready n x := by
  obtain ⟨_,hr,hu,_⟩ := hx
  have hg : x.u/64 < n := by omega
  have ha : aSlot x.r < 16 := by unfold aSlot; omega
  have hb : bSlot x.r x.u < 4 := by unfold bSlot; omega
  have hj : slot x < 64 := by unfold slot; omega
  have hh : half x < 2 := by unfold half; omega
  have va : packetOf (selA x) = aSlot x.r := by
    unfold packetOf selA slot aReg aSlot; omega
  have vb : packetOf (selB x) = 16+4*(x.u/64%2)+bSlot x.r x.u := by
    unfold packetOf selB slot bReg bSlot half; omega
  obtain ⟨a,lg,b,vm,mac⟩ := rank (x.u/64) hh ha hb hj
  refine ⟨mac,?_,?_,a,b,lg,vm,?_,?_,?_⟩
  · unfold acc slot; omega
  · unfold macAt atMac size; omega
  · have idx : slot x/32%2 = x.u%32/16 := by unfold slot; omega
    unfold pos selA aReg
    rw [idx]
    omega
  · have idx : slot x/32%2 = x.u%32/16 := by unfold slot; omega
    unfold pos selB bReg
    rw [idx]
    omega
  intro clock
  rw [va,vb]
  exact ⟨visibleA clock hg hh ha hj,visibleB clock hg hh hb hj⟩

def tokenByte (z : Entry.File) (wave gen s l off : Nat) : Option Nat := do
  let base ← Entry.pair z 48
  let ld ← Entry.rd z 38
  let stride ← Entry.rd z 74
  return base%2^48 + 128*gen + bOffset ld stride wave s l + off

theorem secondAddr {p z t r u pos pa pb}
    (read : Entry.fetch p z t r u = some (pa,pb)) :
    tokenByte z (t/64) (u/64) (bSlot r u) (lb t r u) (8*(u%32/16)+2*(u%4)+pos) =
      some (pb+pos) := by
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
  rw [← read.2]
  simp only [tokenByte,b,lb',s,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Nat.add_sub_cancel,Nat.add_assoc]

#print axioms ready

-- Decode the visible packet, including its issuing lane and the
-- selected byte. A DS read uses the writer selected by LDS coherence.
def fromDS (x : Use) (op : Op) : Option Nat :=
  match op with
  | .ds gen h a =>
    some (32768*(gen%2) + ds (la x.t x.u) a h + pos x (selA x))
  | _ => none

def fromVM (z : Entry.File) (x : Use) (op : Op) : Option Nat :=
  match op with
  | .load gen s => tokenByte z (x.t/64) gen s (lb x.t x.r x.u) (pos x (selB x))
  | _ => none

-- Every admissible choice of the last visible packet is covered.
def Pair (c : Code) (g : Sync.Graph) (ext : Bool) (m b : Nat) (rows : Nat → Nat)
    (x : Use) (pa pb : Nat) :=
  ∀ (clock : Completion 64) (lds : Schedule 64),
    let a := Visible clock (macAt x) (packetOf (selA x))
    let z := Visible clock (macAt x) (packetOf (selB x))
    (∃ i j w, a i ∧ z j ∧ Last lds x w) ∧
    ∀ i j w, a i → z j → Last lds x w →
      fromDS x (event i) = some (addr w) ∧
      globalRead c g ext m b rows w = some pa ∧
      (do
        let f ← (Entry.runWith c g ext m b (x.t/64) (Entry.memory m rows)).toOption
        fromVM f x (event j)) = some pb

def Delivered (c : Code) :=
  ∃ g, Entry.graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ ext i j (rows : Nat → Nat),
    i < 256*m → j < 4096 → rows (i/256*256) < 4 →
    ∀ u byte, u < 4096 → byte < 2 →
      let (b,t,r) := Dispatch.writer m i j
      let k := logical u
      Pair c g ext m b rows ⟨t,r,u,byte⟩
        (Entry.sourceA (rows (i/256*256)) j k+byte) (Entry.sourceB i k+byte)

theorem deliver {c} (entry : Entry.Reading c) : Delivered c := by
  obtain ⟨g,hg,each⟩ := entry
  refine ⟨g,hg,?_⟩
  intro m hm ext i j rows hi hj he u byte hu hb
  dsimp only [Dispatch.writer]
  obtain ⟨table,cell⟩ := each m hm ext i j rows hi hj he
  obtain ⟨z,hz,_,_,_,_,all⟩ := cell
  obtain ⟨p,hp,_,read,_⟩ := all u hu
  obtain ⟨ht,hr,_⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  let t := Interior.owner (i%256) (j%256)
  let r := Interior.source (i%256) (j%256)
  let x : Use := ⟨t,r,u,byte⟩
  have range : InRange 64 x := ⟨ht,hr,hu,hb⟩
  obtain ⟨p',run,pre,_⟩ := table (Entry.supply t u) (by unfold Entry.supply; omega)
  obtain ⟨z',runZ,preZ,_⟩ := table (t/64) (by change t < 512 at ht; omega)
  obtain rfl := Entry.unique hp pre
  obtain rfl := Entry.unique hz preZ
  obtain ⟨_,_,_,ds,vm,_,_,pa,pb,inputs⟩ := ready range
  intro clk lds
  obtain ⟨a,b⟩ := inputs clk
  refine ⟨⟨_,_,_,a,b,latest lds range⟩,?_⟩
  intro k l w ha hb' prev
  rw [only a ha,only b hb',ds,vm]
  refine ⟨?_,?_,?_⟩
  · rw [prev.2.1]
    change fromDS x (.ds (x.u/64) (half x) (aSlot x.r)) = some (offset x)
    simp only [fromDS,pa,offset,Nat.add_assoc]
  · obtain rfl := forced lds range prev
    change (do
      let f ← (Entry.runWith c g ext m (Dispatch.block m (i/256) (j/256)) (Entry.supply t u)
        (Entry.memory m rows)).toOption
      globalByte f (src x)) = _
    rw [run]
    exact firstAddr read
  change (do
    let f ← (Entry.runWith c g ext m (Dispatch.block m (i/256) (j/256)) (t/64)
      (Entry.memory m rows)).toOption
    fromVM f x (.load (x.u/64) (bSlot x.r x.u))) = _
  rw [runZ]
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,fromVM,pb]
  exact secondAddr read

#print axioms deliver

def observed (c : Code) (n w : Nat) := ((play c w n).toOption.getD {}).inputs

def Bound (c : Code) (n : Nat) :=
  (∀ w, w < 8 → (observed c n w).size = size n ∧
    ∀ i, i < size n → (observed c n w)[i]? = some (word (event i))) ∧
  (∀ x, InRange n x → Ready n x) ∧
  (∀ clock : Completion n, ∀ s, s < 4 → clock.done (bAt n s) ≤ vmAt n ∧
    ∀ x, InRange n x → ¬ Visible clock (macAt x) (packetOf (selB x)) (bAt n s))

theorem certify {c} (ok : Checked c n) : Bound c n := by
  refine ⟨?_,fun _ => ready,?_⟩
  · intro w hw
    simp [observed,ok.2.2.2.1 w (by omega),expected,consumer,hw,stream]
    intro i hi
    simp [hi]
  intro clk s hs
  refine ⟨beforeB clk (Nat.le_refl n) hs,?_⟩
  intro x hx seen
  obtain ⟨_,_,_,_,load,_,_,_,_,pair⟩ := ready hx
  have eq := only (pair clk).2 seen
  have final := (rank n (by decide : 0 < 2) (by decide : 0 < 16) hs (by decide : 0 < 64)).2.2.1
  rw [eq,load] at final
  have same := (Op.load.inj final).1
  unfold InRange at hx
  omega

-- Force the interpreter to keep reaching the stop with identical
-- MMAC/barrier counts. Neither the hash nor shape is queried here.
def detected (c : Code) (w pc flip : Nat) :=
  let patched := c.setIfInBounds pc (c[pc]?.getD 0 ^^^ flip)
  let before := observed c 3 w
  let after := observed patched 3 w
  before == stream 3 && after.size == before.size && after != before &&
    ((play patched w 3).toOption.any fun tr =>
      tr.stop == 2633 && tr.macs == 384 && tr.barriers.size == 12)

def rejects (c : Code) :=
  -- Make vmcnt(0) a partial drain. For B, change just the destination
  -- bank. This includes the last unconsumed speculative prefetch.
  detected c 0 690 1 && [879,1060].all (fun pc => detected c 0 pc 1) &&
  [1242,1423].all (fun pc => detected c 4 pc 1) &&
  [685,794,975].all (fun pc => detected c 0 pc (2^44)) &&
  [1157,1338].all (fun pc => detected c 4 pc (2^44))

-- PC 795 is the slot-1 prefetch for the next tile. Changing only
-- VDST[4] redirects it to v196, still read by the current tile.
def redirect (c : Code) := c.setIfInBounds 795 (c[795]?.getD 0 ^^^ 2^44)

def loadTouches (row reg : Nat) : Bool :=
  let dst := (row / radix - 1) / 256 % 256
  row % radix == 0xe05c3000 && dst ≤ reg && reg < dst+4

def aliasCheck (c : Code) :=
  let patched := observed (redirect c) 64 0
  let baseline := observed c 64 0
  baseline[95]? == some (Port.bWord 1 1) &&
    patched[95]? == some (Port.bWord 0 1) &&
    (List.range 108).all fun i =>
      if i = 95 then true else patched[i]? == some (word (event i))

def WrongBank (c : Code) :=
  let log := observed (redirect c) 64 0
  log[1]? = some (Port.bWord 0 1) ∧
  log[95]? = some (Port.bWord 0 1) ∧
  log[macAt early]? = some (word (.use 0 1 0)) ∧
  (∀ i, 95 < i → i < macAt early →
    ∃ row, log[i]? = some row ∧ loadTouches row (selB early) = false) ∧
  loadTouches (Port.bWord 0 1) (selB early) = true ∧
  loadTouches (Port.bWord 1 1) (selB early) = false ∧
  (eager 64).done (bAt 0 1) < (eager 64).done (bAt 1 1) ∧
  (eager 64).done (bAt 1 1) < macAt early ∧
  ∀ ld stride base,
    let off := bOffset ld stride 0 1 (lb 0 0 32)
    base+128*1+off ≠ base+128*0+off

theorem aliasWitness {c} (ok : aliasCheck c = true) : WrongBank c := by
  simp only [aliasCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  have priorWord (i : Nat) (bound : i < 108) (other : i ≠ 95) :
      (observed (redirect c) 64 0)[i]? = some (word (event i)) := by
    simpa only [ite_eq_right other,beq_iff_eq] using ok.2 i bound
  have endAt : macAt early = 107 := rfl
  refine ⟨priorWord 1 (by decide) (by decide),ok.1.2,priorWord 107 (by decide) (by decide),?_,
    by decide,by decide,by decide,by decide,?_⟩
  · intro i lo hi
    have free : ∀ j : Fin 11, loadTouches (word (event (96+j.val))) (selB early) = false :=
      by decide +kernel
    refine ⟨_,priorWord i (by omega) (by omega),?_⟩
    have eq := free ⟨i-96,by omega⟩
    change loadTouches (word (event (96+(i-96)))) _ = _ at eq
    rwa [show 96+(i-96) = i by omega] at eq
  intro ld stride base off
  omega

#print axioms aliasWitness
#print axioms certify
end Hcu.Contiguous.GridRegs
