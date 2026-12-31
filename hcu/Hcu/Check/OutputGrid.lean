import Hcu.Check.WaveMachine

namespace Hcu.Attention.OutputGrid
open Raw CausalSource CausalFlow Accumulator WidePack DynamicChain StoreValue StoreCell
open CausalPath (Kind bound grad)
open WaveMachine (Cursor Launch)

-- Finished wave cursors indexed by head, workgroup and wave ID.
-- The quantified histories and register observations are shared
-- across all cells, including K and V from the same backward launch.
abbrev Logs := Nat → Nat → WaveMachine.State
abbrev Values := Nat → Nat → Nat → Wave Word
abbrev Image := Nat → Option (BitVec 16)

def Complete (c : Code) (g : Sync.Graph) (k : Kind) (logs : Logs) :=
  ∀ h x, h < 2 → x < bound k →
    let run := Launch.mk c g k x
    (∃ n, WaveMachine.Run run WaveMachine.entry n (logs h x)) ∧ WaveMachine.Finished run (logs h x)

def scheduled (logs : Logs) (h x t : Nat) : Cursor :=
  logs h x ⟨t/64%4,by omega⟩

def Ready (c : Code) (g : Sync.Graph) (k : Kind) :=
  (∃ logs, Complete c g k logs) ∧
  ∀ logs, Complete c g k logs → ∀ h x t, h < 2 → x < bound k → t < 256 →
    let p := scheduled logs h x t
    CausalK.Trace g k x (t/64) p.t p.pc p.hist ∧ g[p.pc]? = some .halt

variable {c : Code} {g : Sync.Graph} {k : Kind} {bs : List Group}
  {mode : View} {l : Reconverge.Labels} {qs : List Chain} {fs : List Flow}
  {base h i j t : Nat} {q : Bool} {r : Pack.Route} {xs x : Hist}

theorem ready (work : WaveMachine.Certified c k bs) (hg : Sync.graph c = some g) :
    Ready c g k := by
  obtain ⟨g',hg',all⟩ := work
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  constructor
  · have one (x : Nat) (hx : x < bound k) := (all x hx).2.2.1
    let logs : Logs := fun _ x => if hx : x < bound k then
      Classical.choose (Classical.choose_spec (one x hx)) else WaveMachine.entry
    refine ⟨logs,?_⟩
    intro h x hh hx
    have a := Classical.choose_spec (Classical.choose_spec (one x hx))
    simp only [logs,dite_eq_left hx]
    exact ⟨⟨_,a.1⟩,a.2⟩
  intro logs whole h x t hh hx ht p
  obtain ⟨⟨n,run⟩,done⟩ := whole h x hh hx
  let w : WaveMachine.Wave := ⟨t/64%4,by omega⟩
  obtain ⟨path,halt,_⟩ := ((all x hx).2.2.2.2 n _ run).2.2.2.2 done w
  have eq : t/64 = w.val := by unfold w; simp only; omega
  rw [eq]
  exact ⟨path,halt⟩

-- Invert an aligned byte address. Undefined offsets stay absent.
def flat (base : Nat) (f : Nat → Nat → Nat → Option (BitVec 16)) : Image := fun p =>
  let z := p-base
  if p < base || z ≥ 66048 || z%2 != 0 then none
  else f (z/256%2) (z/512) (z/2%128)

theorem lookup (f : Nat → Nat → Nat → Option (BitVec 16)) (base : Nat)
    (hh : h < 2) (hi : i < 129) (hj : j < 128) :
    flat base f (CausalTail.target base h i j) = f h i j := by
  unfold flat CausalTail.target
  simp only [Nat.add_sub_cancel_left,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  split
  · omega
  congr 1 <;> omega

def writeO (bs : List Group) (j p : Nat) :=
  ∃ (b : Group) (r : Pack.Route), bs = [b] ∧ b.routes[j/8]? = some r ∧ r.store = p

theorem select {gap : Hist} (slot : ∃ b : Group, bs = [b] ∧ b.routes[j/8]? = some r)
    (once : xs.count r.store = 1) (cut : xs = gap ++ r.store :: x) :
    FinalCell.latest (writeO bs j) xs = some (r.store,x) := by
  obtain ⟨b,hb,rp⟩ := slot
  rw [cut] at once ⊢
  apply FinalCell.select ⟨b,r,hb,rp,rfl⟩
  rintro p mem ⟨u,v,hu,rv,rfl⟩
  obtain rfl := List.cons.inj (hb.symm.trans hu) |>.1
  obtain rfl := Option.some.inj (rp.symm.trans rv)
  have := List.count_pos_iff.mpr mem
  simp only [List.count_append,List.count_cons_self] at once
  omega

-- The address map picks a physical thread. The store data register
-- is decoded at the last visit in that thread's own wave history.
noncomputable def imageO (c : Code) (bs : List Group) (logs : Logs) (v : Values) (base : Nat) :=
  flat base fun h i j =>
    let z := 2-i/64
    let t := Placement.owner (i%64) j
    FinalCell.read c (writeO bs j) (v h z (t/64)) (t%64) (j%2) (scheduled logs h z t).hist

noncomputable def imageG (c : Code) (bs : List Group) (q v : Bool)
    (logs : Logs) (vals : Values) (base : Nat) :=
  flat base fun h i j =>
    let w := CausalGrid.last q v h i j
    let hit := FinalCell.target bs q v base h i j
    FinalCell.read c hit (vals h w.x (w.tid/64)) (w.tid%64) (j%2) (scheduled logs h w.x w.tid).hist

theorem present {hit : Nat → Prop} {p}
    (latest : FinalCell.latest hit xs = some (p,x)) (c : Code) (v : Wave Word) (lane b : Nat) :
    (FinalCell.read c hit v lane b xs).isSome := by
  simp [FinalCell.read,latest]

def Forward (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (bs : List Group) :=
  ∃ g, Sync.graph c = some g ∧ Ready c g .out ∧
    ∀ logs, Complete c g .out logs → ∀ base, base+66048 ≤ 2^64 →
      ∀ h i j, h < 2 → i < 129 → j < 128 →
      let z := 2-i/64
      let tid := Placement.owner (i%64) j
      let lane := tid%64
      let p := scheduled logs h z tid
      let dst := CausalTail.target base h i j
      CausalTail.address base h z tid (j/8) (j%2) = dst ∧
      (∀ v, (imageO c bs logs v base dst).isSome) ∧
      ∃ r x, Pack.Payload c r ∧
        FinalCell.latest (writeO bs j) p.hist = some (r.store,x) ∧
        (flags c g (p.pc::p.hist) mode →
          ∃ es, Formula c true g l qs fs r.store x (port r (j%2)) es ∧
            ∀ (vals : Values) a o mac zero active conv,
              let v := vals h z (tid/64)
              Local c true g l v a o mac zero → Live c g v a o lane active →
              StoreMask.OutputCompare c g z tid (history r.store x 1638) active →
              Pack.Sem c (regs v lane r.store x) conv r →
              active x = true ∧
              imageO c bs logs vals base dst =
                some (conv (readValue c v a o mac zero lane r.store x (port r (j%2)) es)))

set_option maxRecDepth 8192 in
theorem forward (work : WaveMachine.Certified c .out bs)
    (stores : StoreMask.Output c l mode qs fs bs) : Forward c l mode qs fs bs := by
  obtain ⟨g,hg,all⟩ := stores
  have can := ready work hg
  refine ⟨g,hg,can,?_⟩
  intro logs grid base mem h i j hh hi hj z tid lane p dst
  obtain ⟨_,addr,r,route,pay,_,issue⟩ := all base h i j mem hh hi hj
  have ht : tid < 256 := by unfold tid Placement.owner; omega
  obtain ⟨tr,halt⟩ := can.2 logs grid h z tid hh (by unfold z; exact
    (show 2-i/64 < 3 by omega)) ht
  obtain ⟨once,gap,x,cut,visit,mask⟩ := issue _ _ _ tr halt
  have latest := select route once cut
  refine ⟨addr,?_,r,x,pay,latest,?_⟩
  · intro vals
    rw [imageO,lookup _ _ hh hi hj]
    exact present latest _ _ _ _
  intro status
  obtain ⟨es,events,out⟩ := FinalCell.value latest pay (visit status)
  refine ⟨es,events,?_⟩
  intro vals a o mac zero active conv v sem live input packed
  have enabled := (mask _ _ _ _ live).2 input
  refine ⟨enabled,?_⟩
  rw [imageO,lookup _ _ hh hi hj]
  exact out v a o mac zero active conv sem live enabled packed

def Gradients (c : Code) (l : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) (bs : List Group) (q : Bool) :=
  ∃ g, Sync.graph c = some g ∧ Ready c g (grad q) ∧
    ∀ logs, Complete c g (grad q) logs → ∀ base, base+66048 ≤ 2^64 →
      ∀ v h i j, h < 2 → i < 129 → j < 128 →
      let w := CausalGrid.last q v h i j
      let lane := w.tid%64
      let p := scheduled logs h w.x w.tid
      let dst := CausalTail.target base h i j
      CausalGrid.Hits q v base h i j w ∧
      (∀ vals, (imageG c bs q v logs vals base dst).isSome) ∧
      ∃ r x es, CausalGrid.Stores bs w r.store ∧ Pack.Payload c r ∧
        FinalCell.latest (FinalCell.target bs q v base h i j) p.hist = some (r.store,x) ∧
        FinalCell.Overlap bs q v base h i j p.hist x ∧
        Formula c true g l qs fs r.store x (port r (j%2)) es ∧
        ∀ (vals : Values) a o mac zero active conv,
          let val := vals h w.x (w.tid/64)
          Local c true g l val a o mac zero → Live c g val a o lane active →
          StoreMask.Compare c g q w active r.store x →
          Pack.Sem c (regs val lane r.store x) conv r →
          active x = true ∧
          imageG c bs q v logs vals base dst =
            some (conv (readValue c val a o mac zero lane r.store x (port r (j%2)) es))

theorem gradients (work : WaveMachine.Certified c (grad q) bs)
    (stores : StoreMask.Gradients c l mode qs fs bs q) : Gradients c l qs fs bs q := by
  obtain ⟨⟨g,hg,final⟩,g',hg',all⟩ := stores
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  have can := ready work hg
  refine ⟨g,hg,can,?_⟩
  intro logs grid base mem v h i j hh hi hj w lane p dst
  obtain ⟨hit,_,_,_,_,_,proof⟩ := final base v h i j mem hh hi hj
  obtain ⟨r,slot,pay,issue⟩ := all base v h i j mem hh hi hj
  have hx : w.x < bound (grad q) := by
    have eq : CausalGrid.width q = bound (grad q) := by cases q <;> rfl
    rw [← eq]
    exact hit.1.1
  obtain ⟨tr,halt⟩ := can.2 logs grid h w.x w.tid hh hx hit.1.2.2.1
  obtain ⟨x,es,latest,chain,result⟩ := issue _ _ _ tr halt
  obtain ⟨_,_,y,_,same,_,overlap,_⟩ := proof _ _ _ tr halt
  obtain rfl := (Prod.mk.inj (Option.some.inj (latest.symm.trans same))).2
  refine ⟨hit,?_,r,x,es,slot,pay,latest,overlap,chain,?_⟩
  · intro vals
    rw [imageG,lookup _ _ hh hi hj]
    exact present latest _ _ _ _
  intro vals a o mac zero active conv val sem live cmp packed
  rw [imageG,lookup _ _ hh hi hj]
  exact result val a o mac zero active conv sem live cmp packed

#print axioms ready
#print axioms forward
#print axioms gradients

-- In particular there is no missing halfword in the 66,048 byte
-- output. The high half of one word and the low half of the next
-- word refer to distinct coordinates even at a row or head boundary.
def Covered (base : Nat) (image : Image) :=
  ∀ p, (image p).isSome = true ↔ base ≤ p ∧ p < base+66048 ∧ (p-base)%2 = 0

theorem cover (base : Nat) (f : Nat → Nat → Nat → Option (BitVec 16))
    (all : ∀ h i j, h < 2 → i < 129 → j < 128 → (flat base f (CausalTail.target base h i j)).isSome) :
    Covered base (flat base f) := by
  intro p
  constructor
  · unfold flat
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    split
    · simp
    intro _
    omega
  rintro ⟨lo,hi,even⟩
  let z := p-base
  have eq : CausalTail.target base (z/256%2) (z/512) (z/2%128) = p := by
    unfold CausalTail.target z
    omega
  rw [← eq]
  exact all _ _ _ (by omega) (by unfold z; omega) (by omega)

def FullO (c : Code) (bs : List Group) :=
  ∃ g, Sync.graph c = some g ∧ (∃ logs, Complete c g .out logs) ∧
    ∀ logs, Complete c g .out logs → ∀ base, base+66048 ≤ 2^64 →
    ∀ vals, Covered base (imageO c bs logs vals base)

def FullG (c : Code) (bs : List Group) (q : Bool) :=
  ∃ g, Sync.graph c = some g ∧ (∃ logs, Complete c g (grad q) logs) ∧
    ∀ logs, Complete c g (grad q) logs → ∀ base, base+66048 ≤ 2^64 →
    ∀ vals v, Covered base (imageG c bs q v logs vals base)

theorem fullO (proof : Forward c l mode qs fs bs) : FullO c bs := by
  obtain ⟨g,hg,runs,all⟩ := proof
  refine ⟨g,hg,runs.1,?_⟩
  intro logs good base mem vals
  apply cover
  intro h i j hh hi hj
  exact (all logs good base mem h i j hh hi hj).2.1 vals

theorem fullG (proof : Gradients c l qs fs bs q) : FullG c bs q := by
  obtain ⟨g,hg,runs,all⟩ := proof
  refine ⟨g,hg,runs.1,?_⟩
  intro logs good base mem vals v
  apply cover
  intro h i j hh hi hj
  exact (all logs good base mem v h i j hh hi hj).2.1 vals

-- Link to the actual dot load. No unconstrained memory parameter
-- and no hypothesis that the requested output happens to be there.
def Handoff (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (bs : List Group) (dot : Array Delta.Inst) :=
  ∃ g, Sync.graph c = some g ∧ Ready c g .out ∧
    ∀ logs, Complete c g .out logs → ∀ base, base+66048 ≤ 2^64 →
      ∀ h i j, h < 2 → i < 129 → j < 128 →
      let z := 2-i/64
      let tid := Placement.owner (i%64) j
      let lane := tid%64
      let p := scheduled logs h z tid
      let u := 512*i + 256*h + 16*(j/8)
      let stripe := 2*Wide.stripe i + j/64
      let addr := base+u+2*(j%8)
      ∃ log, (Wide.run dot h (i/128) (Wide.owner i+j%64/8)).toOption = some log ∧
        (Wide.loadPC stripe,0,u) ∈ log ∧ (Wide.loadPC (stripe+8),1,u) ∈ log ∧
        u+16 ≤ 66048 ∧ CausalTail.address base h z tid (j/8) (j%2) = addr ∧
        (∀ v, (imageO c bs logs v base addr).isSome) ∧
        ∃ r x, Pack.Payload c r ∧ FinalCell.latest (writeO bs j) p.hist = some (r.store,x) ∧
          (flags c g (p.pc::p.hist) mode →
            ∃ es, Formula c true g l qs fs r.store x (port r (j%2)) es ∧
              ∀ (vals : Values) a o mac zero active conv,
                let v := vals h z (tid/64)
                Local c true g l v a o mac zero → Live c g v a o lane active →
                StoreMask.OutputCompare c g z tid (history r.store x 1638) active →
                Pack.Sem c (regs v lane r.store x) conv r →
                active x = true ∧
                imageO c bs logs vals base addr =
                  some (conv (readValue c v a o mac zero lane r.store x (port r (j%2)) es)))

theorem handoff {dot} (proof : Forward c l mode qs fs bs) (read : Wide.Replayed dot) :
    Handoff c l mode qs fs bs dot := by
  obtain ⟨g,hg,runs,all⟩ := proof
  refine ⟨g,hg,runs,?_⟩
  intro logs good base mem h i j hh hi hj z tid lane p u stripe addr
  obtain ⟨log,v,run,dout,out,offset,hi'⟩ := Wide.pairAt read hh hi hj
  have off : v = u := by unfold u; omega
  rw [off] at dout out hi'
  refine ⟨log,run,dout,out,hi',?_⟩
  rw [show addr = CausalTail.target base h i j by unfold addr u CausalTail.target; omega]
  exact all logs good base mem h i j hh hi hj

#print axioms fullO
#print axioms fullG
#print axioms handoff

end Hcu.Attention.OutputGrid
