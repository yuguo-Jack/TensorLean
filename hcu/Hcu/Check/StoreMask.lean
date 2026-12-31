import Hcu.Check.MaskOperands

namespace Hcu.Attention.StoreMask
open Raw CausalSource CausalFlow Accumulator WidePack DynamicChain StoreValue StoreCell
open CausalPath (Kind gate groups)
open CausalGrid (Hits Stores)

-- Independently check the path between the EXEC branch and the store.
-- All edges into the interior have to be fall-through. Reject an EXEC
-- write even if it is followed by a later full-mask restoration.
def span (c : Code) (g : Sync.Graph) (lo hi : Nat) :=
  decide (lo < hi) && linearIn g lo hi && (List.range' lo (hi-lo)).all (sameExec c)

def check (c : Code) (kind : Kind) (bs : List Group) :=
  (Sync.graph c).any fun g =>
    (List.range (groups kind)).all fun i =>
      bs[i]?.any fun b =>
        !b.routes.isEmpty && b.routes.toList.all fun r => span c g (gate kind i) r.store

def erase (c : Code) (kind : Kind) (bs : List Group) :=
  (List.range (groups kind)).all fun i =>
    let lo := gate kind i
    -- K and V share an EXEC gate. Use different one-DWORD sites.
    -- A failed graph construction must never count as mask detection.
    let pc := lo + (if kind == .kv then 6+i%2 else 2)
    let changed := c.setIfInBounds pc 0xbefe0106
    (c[pc]?.any fun row => decide (row < radix)) && sameExec c pc &&
      !sameExec changed pc && (Sync.graph changed).isSome &&
      decide (Sync.graph changed = Sync.graph c) && !check changed kind bs

variable {c : Code} {g : Sync.Graph} {k : Kind} {bs : List Group}
  {r : Pack.Route} {lo hi i j base head lane : Nat} {x : Hist}
  {q v : Bool} {w : CausalGrid.Write}
  {mode : View} {l : Reconverge.Labels} {qs : List Chain} {fs : List Flow}
  {values : Wave Word} {a : Scalar Word} {o : Ops Word} {active : Hist → Bool}

theorem site (ok : check c k bs = true) (hg : Sync.graph c = some g)
    (idx : i < groups k) {b : Group} {p : Nat} (row : bs[i]? = some b) (reg : b.routes[p]? = some r) :
    span c g (gate k i) r.store = true := by
  simp only [check,hg,Option.any_some,List.all_eq_true,List.mem_range] at ok
  have good := ok i idx
  simp only [row,Option.any_some,Bool.and_eq_true,List.all_eq_true] at good
  exact good.2 _ (by simpa using (Array.mem_of_getElem? reg))

theorem gradient (ok : check c (CausalPath.grad q) bs = true)
    (hg : Sync.graph c = some g) (written : Stores bs w hi) :
    span c g (CausalGrad.gate (CausalGrid.visit q w)) hi = true := by
  obtain ⟨b,r,hb,hr,rfl⟩ := written
  have idx : CausalGrid.groupIndex w < groups (CausalPath.grad q) := by
    unfold CausalGrid.groupIndex CausalPath.grad
    cases q <;> cases w.alt <;> cases w.second <;> decide
  have eq : gate (CausalPath.grad q) (CausalGrid.groupIndex w) =
      CausalGrad.gate (CausalGrid.visit q w) := by
    unfold CausalGrid.groupIndex CausalPath.grad CausalGrid.visit
    cases q <;> cases w.alt <;> cases w.second <;> rfl
  rw [← eq]
  exact site ok hg idx hb hr

theorem stable (safe : span c g lo hi = true) (path : Arrive g hi x)
    (sem : Live c g values a o lane active) :
    Arrive g lo (history hi x lo) ∧ active x = active (history hi x lo) := by
  simp only [span,Bool.and_eq_true,decide_eq_true_eq] at safe
  obtain ⟨⟨lt,lin⟩,all⟩ := safe
  have win := window (mode := .ordinary) lin ⟨path,trivial⟩
  have aux (j : Nat) (low : lo ≤ j) (up : j ≤ hi) :
      active (history hi x j) = active (history hi x lo) := by
    induction j with
    | zero => rw [show lo = 0 by omega]
    | succ j ih =>
      by_cases eq : j+1 = lo
      · rw [eq]
      have same := sem.same j _ (win.1 j (by omega) (by omega)).1
        (List.all_eq_true.mp all j (by simp only [List.mem_range'_1]; omega))
      rw [win.2 j (by omega) (by omega),same,ih (by omega) (by omega)]
  exact ⟨(win.1 lo (by omega) (by omega)).1,by simpa [history] using aux hi (by omega) (by omega)⟩

#print axioms stable

-- Cover inactive lanes too. A store issued by an entire wave may
-- have individual lanes that must leave their addresses untouched.
def Precise (c : Code) (k : Kind) (bs : List Group) :=
  ∀ g, Sync.graph c = some g → ∀ i (b : Group) (p : Nat) (r : Pack.Route), i < groups k → bs[i]? = some b →
    b.routes[p]? = some r → ∀ block t x, block < MaskOperands.width k → t < 256 →
      Arrive g r.store x → ∀ values a o active, Live c g values a o (t%64) active →
        MaskOperands.Inputs c g k block t (history r.store x (gate k i)) active →
        active x = decide (MaskOperands.logical k i block t < 129)

theorem precise (exactGate : MaskOperands.Exact c k) (ok : check c k bs = true) :
    Precise c k bs := by
  intro g hg i b p r hi hb hr block t x hx ht path values a o active sem inp
  obtain ⟨visit,same⟩ := stable (site ok hg hi hb hr) path sem
  exact same.trans (exactGate g hg i block t _ active hi hx ht visit inp)

#print axioms precise

def Compare (c : Code) (g : Sync.Graph) (q : Bool) (w : CausalGrid.Write)
    (active : Hist → Bool) (store : Nat) (x : Hist) :=
  MaskOperands.Inputs c g (CausalPath.grad q) w.x w.tid
    (history store x (gate (CausalPath.grad q) (CausalGrid.groupIndex w))) active

def OutputCompare (c : Code) (g : Sync.Graph) (z t : Nat) (x : Hist) (active : Hist → Bool) :=
  MaskOperands.Inputs c g .out z t x active

theorem gradientLive (all : Precise c (CausalPath.grad q) bs)
    (hg : Sync.graph c = some g) (written : Stores bs w hi) (path : Arrive g hi x)
    (test : CausalGrid.Active q v w)
    (sem : Live c g values a o (w.tid%64) active) (cmp : Compare c g q w active hi x) :
    active x = true := by
  have idx : CausalGrid.groupIndex w < groups (CausalPath.grad q) := by
    unfold CausalGrid.groupIndex CausalPath.grad
    cases q <;> cases w.alt <;> cases w.second <;> decide
  have eq : MaskOperands.logical (CausalPath.grad q) (CausalGrid.groupIndex w) w.x w.tid =
      CausalGrid.row q w := by
    unfold MaskOperands.logical MaskOperands.origin MaskOperands.bias CausalPath.grad
      CausalGrid.row CausalGrid.blockRow CausalGrid.visit CausalGrid.groupIndex CausalGrad.bias
    cases q <;> cases w.alt <;> cases w.second <;> rfl
  obtain ⟨b,r,hb,hr,rfl⟩ := written
  have bound : w.x < MaskOperands.width (CausalPath.grad q) := by
    have h := test.1
    cases q <;> exact h
  exact (all g hg _ _ _ _ idx hb hr _ _ _ bound test.2.2.1 path _ _ _ _ sem cmp).trans
    (decide_eq_true (eq.symm ▸ test.2.2.2.2.2.2))

def Gradients (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (bs : List Group) (q : Bool) :=
  FinalCell.Final c l mode qs fs bs q ∧
  ∃ g, Sync.graph c = some g ∧
    ∀ base v h i j, base+66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let w := CausalGrid.last q v h i j
      let hit := FinalCell.target bs q v base h i j
      let lane := w.tid%64
      ∃ r, Stores bs w r.store ∧ Pack.Payload c r ∧
        ∀ t stop xs, CausalK.Trace g (CausalPath.grad q) w.x (w.tid/64) t stop xs →
          g[stop]? = some .halt →
          ∃ x es, FinalCell.latest hit xs = some (r.store,x) ∧
            Formula c true g l qs fs r.store x (port r (j%2)) es ∧
            ∀ values a o mac z active conv, Local c true g l values a o mac z →
              Live c g values a o lane active → Compare c g q w active r.store x →
              Pack.Sem c (regs values lane r.store x) conv r →
              active x = true ∧
              FinalCell.read c hit values lane (j%2) xs =
                some (conv (readValue c values a o mac z lane r.store x (port r (j%2)) es))

theorem gradients (checkedMasks : Precise c (CausalPath.grad q) bs) (done : FinalCell.Final c l mode qs fs bs q) :
    Gradients c l mode qs fs bs q := by
  refine ⟨done,?_⟩
  obtain ⟨g,hg,all⟩ := done
  refine ⟨g,hg,?_⟩
  intro base v h i col mem hh hi hj w hit lane
  obtain ⟨valid,_,_,r,store,pay,each⟩ := all base v h i col mem hh hi hj
  refine ⟨r,store,pay,?_⟩
  intro t stop xs tr halt
  obtain ⟨_,gap,x,cut,which,_,_,es,formula,out⟩ := each t stop xs tr halt
  obtain ⟨_,atPC⟩ := past tr cut
  have arr := CausalPath.arrive (CausalK.base atPC)
  refine ⟨x,es,which,formula,?_⟩
  intro values a o mac z active conv sem live cmp cast
  have on := gradientLive checkedMasks hg store arr valid.1 live cmp
  exact ⟨on,out _ _ _ _ _ _ _ sem live on cast⟩

#print axioms gradients

-- Forward has a single compare, PC 291, and one saved-EXEC gate,
-- PCs 1637..1638. Active rows are determined by z and the thread.
def Output (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (bs : List Group) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base h i j, base+66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let z := 2-i/64
      let tid := Placement.owner (i%64) j
      CausalTail.enabled z tid = true ∧
      CausalTail.address base h z tid (j/8) (j%2) = CausalTail.target base h i j ∧
      ∃ r, (∃ b : Group, bs = [b] ∧ b.routes[j/8]? = some r) ∧ Pack.Payload c r ∧
        c[r.store]? = some (two (0xdc708000+16*(j/8)) (0x7f0001+256*r.data)) ∧
        ∀ t stop xs, CausalK.Trace g .out z (tid/64) t stop xs → g[stop]? = some .halt →
          xs.count r.store = 1 ∧ ∃ gap x, xs = gap ++ r.store::x ∧
            (flags c g (stop::xs) mode → AtVisit c g l qs fs r (tid%64) (j%2) x) ∧
            ∀ values a o active, Live c g values a o (tid%64) active →
              Arrive g 1638 (history r.store x 1638) ∧
              (OutputCompare c g z tid (history r.store x 1638) active → active x = true)

theorem output {s j e}
    (gates : MaskOperands.Exact c .out)
    (ok : check c .out bs = true)
    (path : CausalPath.Certified c .out bs)
    (tail : CausalTail.Certified c bs)
    (checked : StoreValue.Certified c l (.norm s j e) qs fs (allRoutes bs)) :
    Output c l (.norm s j e) qs fs bs := by
  obtain ⟨_,g,u,_,hg,rfl,_,_,_,_,one⟩ := tail
  refine ⟨g,hg,?_⟩
  intro base h i col mem hh hi hj z tid
  obtain ⟨act,eq,_,_,_,r,rp,pay,word,_⟩ := one base h i col mem hh hi hj
  have enabled := act.2.2.2.2.2
  have safe := StoreMask.site ok hg (i:=0) (by decide) (b:=u) rfl rp
  rw [show gate .out 0 = 1638 from rfl] at safe
  have once : CausalK.Once g .out z tid r.store := by
    intro t a xs tr done
    exact CausalPath.output path act (b:=u) rfl rp hg (CausalK.base tr) done
  have seen := StoreCell.issue checked hg (StoreCell.member (by simp) rp)
    (by omega : col%2 < 2) (by simp) once
  refine ⟨enabled,eq,r,⟨_,rfl,rp⟩,pay,word,?_⟩
  intro t stop xs tr done
  obtain ⟨ct,gap,x,cut,visit⟩ := seen _ _ _ tr done
  obtain ⟨_,atPC⟩ := past tr cut
  have arr := CausalPath.arrive (CausalK.base atPC)
  refine ⟨ct,gap,x,cut,visit,?_⟩
  intro values a o active live
  obtain ⟨atGate,unchanged⟩ := stable safe arr live
  refine ⟨atGate,?_⟩
  intro cmp
  have input := gates g hg 0 z tid _ active (by decide) act.2.1 act.2.2.1 atGate cmp
  have good := (CausalTail.live act.2.1 act.2.2.1).mp enabled
  exact unchanged.trans (input.trans (decide_eq_true (by
    simpa [MaskOperands.logical,MaskOperands.origin,MaskOperands.bias,CausalTail.logical] using good)))

#print axioms output

def ToWide (c : Code) (l : Reconverge.Labels) (mode : View) (qs : List Chain)
    (fs : List Flow) (dot : Array Delta.Inst) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base h i j, base+66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let z := 2-i/64
      let tid := Placement.owner (i%64) j
      let p := 2*Wide.stripe i + j/64
      let dst := CausalTail.address base h z tid (j/8) 0
      ∃ log u r, (Wide.run dot h (i/128) (Wide.owner i + j%64/8)).toOption = some log ∧
        (Wide.loadPC p,0,u) ∈ log ∧ (Wide.loadPC (p+8),1,u) ∈ log ∧
        u+16 ≤ 66048 ∧ dst+2*(j%2) = base+u+2*(j%8) ∧
        c[r.store]? = some (two (0xdc708000+16*(j/8)) (0x7f0001+256*r.data)) ∧
        ∀ t endPC xs, CausalK.Trace g .out z (tid/64) t endPC xs → g[endPC]? = some .halt →
          xs.count r.store = 1 ∧ ∃ gap x, xs = gap ++ r.store::x ∧
          (flags c g (endPC::xs) mode →
            ∃ es, Formula c true g l qs fs r.store x (port r (j%2)) es ∧
            ∀ values a o mac zero active conv (buffer : Nat → BitVec 16),
              Local c true g l values a o mac zero → Live c g values a o (tid%64) active →
              OutputCompare c g z tid (history r.store x 1638) active →
              Pack.Sem c (regs values (tid%64) r.store x) conv r →
              (∀ b, b < 2 → buffer (dst+2*b) = CausalTail.halfWord (values (tid%64) x r.data 2) b) →
              buffer (base+u+2*(j%8)) =
                conv (readValue c values a o mac zero (tid%64) r.store x (port r (j%2)) es))

theorem wide {dot} (actual : Output c l mode qs fs bs) (replayed : Wide.Replayed dot) :
    ToWide c l mode qs fs dot := by
  obtain ⟨g,hg,all⟩ := actual
  refine ⟨g,hg,?_⟩
  intro base h i j mem hh hi hj z tid p dst
  obtain ⟨_,eq,r,_,_,word,issued⟩ := all base h i j mem hh hi hj
  obtain ⟨log,u,run,dout,out,off,lim⟩ := Wide.pairAt replayed hh hi hj
  have addr : dst+2*(j%2) = base+u+2*(j%8) := by
    have same : CausalTail.target base h i j = base+u+2*(j%8) := by
      unfold CausalTail.target
      omega
    rw [← same,← eq]
    simp [dst,CausalTail.address,z,tid]
  refine ⟨log,u,r,run,dout,out,lim,addr,word,?_⟩
  intro t pc xs tr done
  obtain ⟨once,gap,x,cut,visit,mask⟩ := issued t pc xs tr done
  refine ⟨once,gap,x,cut,?_⟩
  intro f
  obtain ⟨es,form,copy⟩ := StoreCell.deliver (visit f) (by omega) addr
  refine ⟨es,form,?_⟩
  intro values a o mac zero active conv buffer localOK live gateBit cast written
  have enabled := (mask _ _ _ _ live).2 gateBit
  exact copy _ _ _ _ _ _ _ _ localOK live enabled cast written

#print axioms wide
end Hcu.Attention.StoreMask
