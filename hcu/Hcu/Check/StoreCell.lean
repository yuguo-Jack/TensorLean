import Hcu.Check.StoreValue
import Hcu.Check.StoreJoin

namespace Hcu.Attention.StoreCell
open Raw CausalSource CausalFlow Accumulator WidePack DynamicChain StoreValue

-- The byte offset into the DWORD, not the address of a new 16-bit store.
def halfword (d : BitVec 32) (b : Nat) : BitVec 16 := d.extractLsb' (16*b) 16

theorem splitWord (hi lo : BitVec 16) {b : Nat} (hb : b < 2) :
    halfword (hi ++ lo) b = if b = 0 then lo else hi := by
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl <;> unfold halfword <;> bv_decide

variable {c : Code} {g : Sync.Graph} {l : Reconverge.Labels} {mode : View}
  {qs : List Chain} {fs : List Flow} {bs : List Group} {rs : List Pack.Route}
  {r : Pack.Route} {x : Hist} {b : Nat}

def port (r : Pack.Route) (b : Nat) := if b = 0 then left r else right r

-- A *single* event sequence works for all arithmetic interpretations,
-- including noncommutative multiplication and device-specific rounding.
def AtVisit (c : Code) (g : Sync.Graph) (l : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) (r : Pack.Route) (lane b : Nat) (x : Hist) :=
  ∃ es, Formula c true g l qs fs r.store x (port r b) es ∧
    ∀ v a o mac z active conv, Local c true g l v a o mac z →
      Live c g v a o lane active → active x = true →
      Pack.Sem c (regs v lane r.store x) conv r →
      halfword (v lane x r.data 2) b =
        conv (readValue c v a o mac z lane r.store x (port r b) es)

theorem project (checked : StoreValue.Certified c l mode qs fs rs) (hg : Sync.graph c = some g)
    (mem : r ∈ rs) (hb : b < 2) {tid : Nat} (arr : Execution c g r.store x mode) :
    AtVisit c g l qs fs r (tid%64) b x := by
  obtain ⟨g',eq,all⟩ := checked
  obtain rfl := Option.some.inj (eq.symm.trans hg)
  obtain ⟨lo,hi,L,H,both⟩ := (all r mem).2 _ arr
  by_cases h : b = 0
  · refine ⟨lo,by simpa [port,h] using L,?_⟩
    intro v a o mac z active conv sem live hit cast
    rw [both _ _ _ _ _ _ _ _ sem (by omega) live hit cast,splitWord _ _ hb]
    simp [port,h]
  · refine ⟨hi,by simpa [port,h] using H,?_⟩
    intro v a o mac z active conv sem live hit cast
    rw [both _ _ _ _ _ _ _ _ sem (by omega) live hit cast,splitWord _ _ hb]
    simp [port,h]

theorem member {u : Group} {k : Nat} (m : u ∈ bs) (index : u.routes[k]? = some r) :
    r ∈ allRoutes bs := by
  obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp index
  exact List.mem_flatMap.mpr ⟨u,m,List.mem_iff_getElem.mpr
    ⟨k,by simpa using lt,by simpa using eq⟩⟩

theorem past {kind a w t i pc log gap}
    (run : CausalK.Trace g kind a w t i log) (cut : log = gap ++ pc :: x) :
    ∃ u, CausalK.Trace g kind a w u pc x := by
  induction gap generalizing log t i with
  | nil =>
    cases run with
    | start => simp at cut
    | next prev _ _ _ _ =>
      simp only [List.nil_append,List.cons.injEq] at cut
      obtain ⟨rfl,rfl⟩ := cut
      exact ⟨_,prev⟩
  | cons j tail ih =>
    cases run with
    | start => simp at cut
    | next prev _ _ _ _ => exact ih prev (List.cons.inj cut).2

def flagsBefore {log suffix gap : Hist} (f : Flags c g log) (eq : log = gap ++ suffix) :
    Flags c g suffix :=
  { f with
    jump := by
      intro pc j h extra path op scc
      apply f.jump pc j h (gap++extra) _ op scc
      rw [eq,path,List.append_assoc] }

-- Only forward normalization requires SCC and EXEC information. Use the
-- completed wave's flags, restricted to the history of the unique store.
def flags (c : Code) (g : Sync.Graph) (xs : Hist) : View → Prop
  | .norm _ _ _ => Nonempty (Flags c g xs)
  | _ => True

def Issued (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (kind : CausalPath.Kind)
    (a tid b : Nat) (r : Pack.Route) :=
  ∀ t i xs, CausalK.Trace g kind a (tid/64) t i xs → g[i]? = some .halt →
    xs.count r.store = 1 ∧
    ∃ gap x, xs = gap ++ r.store::x ∧
      (flags c g (i::xs) mode → AtVisit c g l qs fs r (tid%64) b x)

theorem issue {a tid kind}
    (checked : StoreValue.Certified c l mode qs fs rs) (hg : Sync.graph c = some g)
    (mem : r ∈ rs) (hb : b < 2) (query : mode = .query → kind = .dq)
    (once : CausalK.Once g kind a tid r.store) :
    Issued c g l mode qs fs kind a tid b r := by
  intro t i xs tr done
  have ct := once t i xs tr done
  have member' : r.store ∈ xs := List.count_pos_iff.mp (by rw [ct]; decide)
  obtain ⟨gap,x,eq⟩ := List.append_of_mem member'
  refine ⟨ct,gap,x,eq,?_⟩
  intro f
  apply project checked hg mem hb
  obtain ⟨u,pre⟩ := past tr eq
  have arr := CausalPath.arrive (CausalK.base pre)
  cases mode with
  | ordinary => exact arr
  | query =>
    obtain rfl := query rfl
    exact ⟨_,_,_,pre⟩
  | norm s j e =>
    obtain ⟨fl⟩ := f
    exact ⟨arr,⟨flagsBefore fl (gap:=i::gap) (by rw [eq]; rfl)⟩⟩

def Forward (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base h i j, base + 66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let z := 2-i/64
      let tid := Placement.owner (i%64) j
      CausalTail.Active h z tid (j/8) (j%2) ∧
      CausalTail.address base h z tid (j/8) (j%2) = CausalTail.target base h i j ∧
      ∃ r, Pack.Payload c r ∧
        c[r.store]? = some (two (0xdc708000+16*(j/8)) (0x7f0001+256*r.data)) ∧
        Issued c g l mode qs fs .out z tid (j%2) r

theorem forward {s j e} (path : CausalPath.Certified c .out bs)
    (tail : CausalTail.Certified c bs)
    (checked : StoreValue.Certified c l (.norm s j e) qs fs (allRoutes bs)) :
    Forward c l (.norm s j e) qs fs := by
  obtain ⟨_,g,u,_,hg,rfl,_,_,_,_,one⟩ := tail
  refine ⟨g,hg,?_⟩
  intro base h i col mem hh hi hj z tid
  obtain ⟨act,eq,_,_,_,r,rp,pay,word,_⟩ := one base h i col mem hh hi hj
  refine ⟨act,eq,r,pay,word,issue checked hg (member (by simp) rp) (by omega) (by simp) ?_⟩
  intro t a xs tr done
  exact CausalPath.output path act (b:=u) rfl rp hg (CausalK.base tr) done

open CausalGrid (Ordered Hits SameThread)

def Backward (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (q : Bool) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base v h i j, base + 66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let w := CausalGrid.last q v h i j
      Hits q v base h i j w ∧ w.half = j%2 ∧
      (∀ stamp, Ordered q v stamp → ∀ u, Hits q v base h i j u →
        SameThread u w ∧ (u = w ∨ stamp u < stamp w)) ∧
      ∃ r, Pack.Payload c r ∧
        c[r.store]? = some (two (0xdc708000+16*w.k)
          (0x7f0000+256*r.data+CausalGrad.dst (CausalGrid.visit q w))) ∧
        Issued c g l mode qs fs (CausalPath.grad q) w.x w.tid (j%2) r

theorem backward {q : Bool} (path : CausalPath.Certified c (CausalPath.grad q) bs)
    (grid : CausalGrid.Certified c q bs)
    (checked : StoreValue.Certified c l mode qs fs (allRoutes bs))
    (query : mode = .query → q = true) :
    Backward c l mode qs fs q := by
  obtain ⟨⟨g,hg,_⟩,_,binding,_,_⟩ := grid
  refine ⟨g,hg,?_⟩
  intro base v h i j mem hh hi hj w
  have hit : Hits q v base h i j w :=
    (CausalGrid.latest q v _ (CausalGrid.passClock q v) hh hi hj).1
  have half : w.half = j%2 := by
    simp only [w,CausalGrid.last]
    split <;> rfl
  obtain ⟨_,_,u,r,_,_,hu,hr,_,_,word,pay,_⟩ := binding v w base hit.1 mem
  have member' : u ∈ bs := List.mem_of_getElem? hu
  refine ⟨hit,half,fun stamp ord => (CausalGrid.latest (base:=base) q v stamp ord hh hi hj).2,
    r,pay,word,issue checked hg (member member' hr) (by omega) ?_ ?_⟩
  · intro hq
    rw [query hq]
    rfl
  intro t a xs tr done
  exact CausalPath.gradient path hit.1 ⟨u,r,hu,hr,rfl⟩ hg (CausalK.base tr) done

-- Track the exact history chosen by the raw Entry interpreter. This is
-- definitionally the same stop test and choice stream as Entry.run.
def trail (c : Code) (p : Dense.Program) (g : Sync.Graph) (k : Nat)
    (choices : Nat → Bool) : Nat → Entry.State → Hist → Option Hist
  | 0, _, _ => none
  | fuel+1, s, xs =>
    if s.pc == (Address.span k).2 then some xs else
    match Entry.advance k c p g s with
    | none => none
    | some (.step t) => trail c p g k choices fuel t (s.pc::xs)
    | some (.fork a b) => trail c p g k choices fuel (if choices fuel then b else a) (s.pc::xs)

def Record (c : Code) (g : Sync.Graph) (s : Entry.State) (xs : Hist) :=
  Arrive g s.pc xs ∧ s.log.map Prod.fst = xs.filter (Entry.logs c)

theorem recordStep {s t : Entry.State} (step : Entry.validStep c g s t = true)
    (prior : Record c g s x) : Record c g t (s.pc::x) := by
  simp only [Entry.validStep,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at step
  obtain ⟨⟨node,eq,ok⟩,log⟩ := step
  refine ⟨.next prior.1 eq ?_,?_⟩
  · cases node <;> simp [Exec.Edges] at ok ⊢ <;> exact ok
  rw [log,prior.2,List.filter_cons]

theorem valid {s p k m} (step : Entry.advance k c p g s = some m) :
    match m with
    | .step t => Entry.validStep c g s t = true
    | .fork a b => Entry.validStep c g s a = true ∧ Entry.validStep c g s b = true := by
  unfold Entry.advance at step
  split at step
  · contradiction
  · split at step
    · rename_i h
      cases step
      exact h
    contradiction
  · split at step
    · rename_i h
      cases step
      exact Bool.and_eq_true _ _ |>.mp h
    contradiction

theorem along {p k choices n s t}
    (run : Entry.run c p g k choices n s = some t) (rec : Record c g s x) :
    ∃ xs, trail c p g k choices n s x = some xs ∧ Record c g t xs := by
  induction n generalizing s x with
  | zero => contradiction
  | succ n ih =>
    rw [Entry.run] at run
    rw [trail]
    split
    · rename_i eq
      rw [ite_eq_left eq] at run
      cases run
      exact ⟨_,rfl,rec⟩
    rename_i ne
    rw [ite_eq_right ne] at run
    cases h : Entry.advance k c p g s with
    | none => simp [h] at run
    | some m =>
      cases m with
      | step t =>
        simp only [h] at run
        exact ih run (recordStep (valid h) rec)
      | fork a b =>
        simp only [h] at run
        have both : Entry.validStep c g s a = true ∧ Entry.validStep c g s b = true := valid h
        cases e : choices n
        · rw [e] at run
          exact ih run (recordStep both.1 rec)
        · rw [e] at run
          exact ih run (recordStep both.2 rec)

def Logged (c : Code) (p : Dense.Program) (g : Sync.Graph) (k : Nat)
    (choices : Nat → Bool) (s : Output.Site) (r : Pack.Route)
    (l : Reconverge.Labels) (mode : View) (qs : List Chain) (fs : List Flow) :=
  ∃ xs gap x, trail c p g k choices Entry.fuel (Entry.start k s.x) [] = some xs ∧
    xs.count r.store = 1 ∧ xs = gap ++ r.store::x ∧ Arrive g r.store x ∧
    (flags c g xs mode → AtVisit c g l qs fs r (s.tid%64) s.b x)

theorem logged {p k choices o s f hit}
    (reach : Entry.Reached c p k g o s choices f hit) (pc : hit.pc = r.store)
    (checked : StoreValue.Certified c l mode qs fs rs) (hg : Sync.graph c = some g)
    (mem : r ∈ rs) (hb : s.b < 2) (plain : mode ≠ .query) :
    Logged c p g k choices s r l mode qs fs := by
  obtain ⟨t,run,_,_,_,once,_⟩ := reach
  obtain ⟨xs,witness,arr,eq⟩ := along run (x:=[]) ⟨.start,rfl⟩
  have logCount : (t.log.map Prod.fst).count r.store = 1 := by
    rw [pc] at once
    rw [List.count_eq_countP,List.countP_map]
    exact once
  have store : Entry.logs c r.store = true := by
    obtain ⟨_,_,each⟩ := checked
    exact beq_iff_eq.mpr (each r mem).1.1
  rw [eq,List.count_filter store] at logCount
  obtain ⟨gap,x,atPC⟩ := List.append_of_mem (show r.store ∈ xs from
    List.count_pos_iff.mp (by rw [logCount]; decide))
  have here := earlier arr atPC
  refine ⟨xs,gap,x,witness,logCount,atPC,here,?_⟩
  intro flagsEnd
  apply project checked hg mem hb
  cases mode with
  | ordinary => exact here
  | query => contradiction
  | norm s b e =>
    obtain ⟨fl⟩ := flagsEnd
    exact ⟨here,⟨flagsBefore fl atPC⟩⟩

-- D64 has two control projections. Keep their choice streams independent.
-- Recover a unique visit with the raw interpreter's own choice stream.
def Narrow (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (p : Dense.Program) (k : Nat)
    (events : List Dense.Event) :=
  ∀ o, Output.kind o = k → ∀ i h j, i < 128 → h < 2 → j < 64 →
    let s := Output.canonical o i h j
    ∀ rawChoices denseChoices, ∃ g f stores hit r,
      Sync.graph c = some g ∧ hit.pc = r.store ∧
      Entry.Reached c p k g o s rawChoices f hit ∧ Lanes.Routed o s i j ∧
      Dense.run p denseChoices 512 (Dense.initial s.x) = some (events,stores) ∧
      stores.count r.store = 1 ∧ Pack.Payload c r ∧
      (∀ (base : Output.Port → Nat) (other : Nat → Nat), base o + 32768 ≤ 2^64 →
        StoreJoin.address c hit (Entry.env f base s other) (j%2) = base o + Output.lin i h j) ∧
      Logged c p g k rawChoices s r l mode qs fs

theorem narrow {p k events} (joined : StoreJoin.Checked c p k rs events)
    (checked : StoreValue.Certified c l mode qs fs rs) (plain : mode ≠ .query) :
    Narrow c l mode qs fs p k events := by
  intro o ko i h j hi hh hj s rawChoices denseChoices
  obtain ⟨g,_,f,stores,hit,r,hg,_,_,m,pc,_,_,reach,routed,_,run,once,pay,addr⟩ :=
    joined.2.2.2.2 o ko i h j hi hh hj rawChoices denseChoices
  rw [pc] at once
  exact ⟨g,f,stores,hit,r,hg,pc,reach,routed,run,once,pay,fun base other lim =>
    (addr base other lim).1,logged reach pc checked hg m (by change j%2 < 2; omega) plain⟩

-- No arithmetic is hidden in the visibility premise. It only copies the
-- two raw halves of one DWORD into memory at byte addresses dst+0,dst+2.
def Delivery (c : Code) (g : Sync.Graph) (l : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) (r : Pack.Route) (lane b : Nat) (x : Hist)
    (dst read : Nat) :=
  ∃ es, Formula c true g l qs fs r.store x (port r b) es ∧
    ∀ v a o mac z active conv (mem : Nat → BitVec 16),
      Local c true g l v a o mac z → Live c g v a o lane active → active x = true →
      Pack.Sem c (regs v lane r.store x) conv r →
      (∀ d, d < 2 → mem (dst+2*d) = CausalTail.halfWord (v lane x r.data 2) d) →
      mem read = conv (readValue c v a o mac z lane r.store x (port r b) es)

theorem deliver {dst read lane : Nat}
    (visit : AtVisit c g l qs fs r lane b x) (hb : b < 2) (eq : dst+2*b = read) :
    Delivery c g l qs fs r lane b x dst read := by
  obtain ⟨es,der,ev⟩ := visit
  refine ⟨es,der,?_⟩
  intro v a o mac z active conv mem sem live hit cast copied
  have same (d : BitVec 32) : CausalTail.halfWord d b = halfword d b := by
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl <;>
      unfold CausalTail.halfWord halfword <;> bv_decide
  rw [← eq,copied _ hb,same,ev _ _ _ _ _ _ _ sem live hit cast]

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
            Delivery c g l qs fs r (tid%64) (j%2) x dst (base+u+2*(j%8)))

theorem wide {dot} (actual : Forward c l mode qs fs) (replayed : Wide.Replayed dot) :
    ToWide c l mode qs fs dot := by
  obtain ⟨g,hg,all⟩ := actual
  refine ⟨g,hg,?_⟩
  intro base h i j mem hh hi hj z tid p dst
  obtain ⟨_,eq,r,_,word,issued⟩ := all base h i j mem hh hi hj
  obtain ⟨log,u,run,dout,out,off,lim⟩ := Wide.pairAt replayed hh hi hj
  have addr : dst+2*(j%2) = base+u+2*(j%8) := by
    have same : CausalTail.target base h i j = base+u+2*(j%8) := by
      unfold CausalTail.target
      omega
    rw [← same,← eq]
    simp [dst,CausalTail.address,z,tid]
  refine ⟨log,u,r,run,dout,out,lim,addr,word,?_⟩
  intro t pc xs tr done
  obtain ⟨once,gap,x,cut,visit⟩ := issued t pc xs tr done
  exact ⟨once,gap,x,cut,fun f => deliver (visit f) (by omega) addr⟩

def ToDense (c : Code) (l : Reconverge.Labels) (mode : View) (qs : List Chain)
    (fs : List Flow) (p : Dense.Program) (dot : Array Delta.Inst) :=
  ∀ (base : Output.Port → Nat) (other : Nat → Nat) h i j, base .out+32768 ≤ 2^64 →
    h < 2 → i < 128 → j < 64 →
    let s := Output.canonical .out i h j
    ∀ choices, ∃ g f hit r log u xs gap x,
      Sync.graph c = some g ∧ Entry.Reached c p 0 g .out s choices f hit ∧ hit.pc = r.store ∧
      (Delta.walk dot h (Delta.owner i + j/8)).toOption = some log ∧
      (Delta.loadPC (i/32),0,u) ∈ log ∧ (Delta.loadPC (i/32+4),1,u) ∈ log ∧
      u+16 ≤ 32768 ∧
      trail c p g 0 choices Entry.fuel (Entry.start 0 s.x) [] = some xs ∧
      xs.count r.store = 1 ∧ xs = gap ++ r.store::x ∧
      let dst := StoreJoin.address c hit (Entry.env f base s other) 0
      dst+2*(j%2) = base .out+u+2*(j%8) ∧
      (flags c g xs mode → Delivery c g l qs fs r (s.tid%64) (j%2) x dst
        (base .out+u+2*(j%8)))

theorem dense {p events dot} (actual : Narrow c l mode qs fs p 0 events)
    (replayed : Delta.Replayed dot) : ToDense c l mode qs fs p dot := by
  intro base other h i j mem hh hi hj s choices
  obtain ⟨g,f,_,hit,r,hg,pc,reach,_,_,_,_,eq,xs,gap,x,run,once,cut,_,visit⟩ :=
    actual .out rfl i h j hi hh hj choices (fun _ => false)
  obtain ⟨log,u,_,walk,dout,out,off,lim⟩ := Delta.pairAt replayed hh hi hj
  refine ⟨g,f,hit,r,log,u,xs,gap,x,hg,reach,pc,walk,dout,out,lim,run,once,cut,?_⟩
  intro dst
  have addr : dst+2*(j%2) = base .out+u+2*(j%8) := by
    have target := eq base other mem
    change StoreJoin.address c hit (Entry.env f base s other) (j%2) =
      base .out + Output.lin i h j at target
    unfold dst StoreJoin.address Output.lin at *
    omega
  exact ⟨addr,fun flagsEnd => deliver (visit flagsEnd) (by change j%2 < 2; omega) addr⟩

#print axioms dense
#print axioms wide

#print axioms project
#print axioms forward
#print axioms backward
#print axioms narrow

end Hcu.Attention.StoreCell
