import Hcu.Check.WaveMachine

namespace Hcu.Attention.BarrierFault
open Raw
open WaveMachine
open CausalPath (Kind gate stop groups active bound)

-- Replace a single, non-control DWORD in the last partial tile.
-- The altered image is used only in the offline semantics.
def arm (k : Kind) := if k == .out then 0 else 2
def pc (k : Kind) := gate k (arm k) + if k == .kv then 6 else 2
def edit (c : Code) (k : Kind) := c.setIfInBounds (pc k) 0xbf8a0000
def patched (g : Sync.Graph) (k : Kind) := g.setIfInBounds (pc k) (.barrier (pc k+1))

def change (l : Launch) : Launch :=
  ⟨edit l.code l.kind,patched l.graph l.kind,l.kind,l.block⟩

-- Is the divergent site after the last required event?
def afterLast (c : Code) (g : Sync.Graph) (k : Kind) :=
  let len := (CausalK.expected c k 0).length
  let labels := CausalK.propose c g k 0
  (List.range 4).all fun t => (CausalK.label g labels t (pc k)).getD len == len

def check (c : Code) (k : Kind) :=
  (Sync.graph c).any fun g =>
    afterLast c g k && (c[pc k]?.any fun v => decide (v < radix ∧ v ≠ 0xbf8a0000)) &&
    decide (g[pc k]? = some (.edge (pc k+1) (pc k+1))) &&
    decide (Sync.graph (edit c k) = some (patched g k)) &&
    CausalChoice.evalAll (edit c k) k &&
    CausalPath.check c g k (arm k) true && CausalPath.check c g k (arm k) false

structure Fault (l : Launch) : Prop where
  valid : Checked l
  first : l.block = 0
  last : afterLast l.code l.graph l.kind = true
  raw : ∃ v, l.code[pc l.kind]? = some v ∧ v < radix ∧ v ≠ 0xbf8a0000
  localPC : l.graph[pc l.kind]? = some (.edge (pc l.kind+1) (pc l.kind+1))
  branch : CausalChoice.agrees (edit l.code l.kind) l.kind
  visits : ∀ b, CausalPath.check l.code l.graph l.kind (arm l.kind) b = true

variable {l : Launch} {w : Wave} {p : Cursor} {j n : Nat} {s u : State}

theorem bounds (k : Kind) :
    arm k < groups k ∧ gate k (arm k) < pc k ∧ pc k < stop k (arm k) ∧
    active k (arm k) 0 0 = true ∧
    (∀ w : Wave, w ≠ 0 → active k (arm k) 0 w = false) ∧
    (∀ a : Fin (groups k), pc k ≠ gate k a) := by
  cases k <;> decide +kernel

theorem fetch (f : Fault l) :
    sync (change l) (pc l.kind) = true ∧ sync l (pc l.kind) = false := by
  obtain ⟨v,h,lt,ne⟩ := f.raw
  have sz := (getElem?_eq_some_iff.mp h).choose
  constructor
  · simp [sync,fst,change,edit,sz,radix]
  · unfold sync fst
    rw [h,Option.getD_some,Nat.mod_eq_of_lt lt]
    exact beq_eq_false_iff_ne.mpr ne

theorem elsewhere {i} (ne : i ≠ pc l.kind) :
    sync (change l) i = sync l i ∧ (change l).graph[i]? = l.graph[i]? := by
  simp [change,edit,patched,sync,fst,Ne.symm ne]

theorem target (f : Fault l) {a} (ha : a < groups l.kind) :
    (change l).graph[gate l.kind a]? =
      some (.edge (gate l.kind a+1) (stop l.kind a)) := by
  have diff := (bounds l.kind).2.2.2.2.2 ⟨a,ha⟩
  exact (elsewhere (l:=l) (Ne.symm diff)).2.trans (f.valid.targets a ha)

theorem samePC (f : Fault l) (w : Wave) (p : Cursor) (j : Nat) :
    choosePC (change l) w p j = choosePC l w p j := by
  have shape : (change l).kind = l.kind := rfl
  have idx : (change l).block = l.block := rfl
  simp only [choosePC,MaskTrace.scalar,shape,idx]
  congr 1
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro d
    apply forall_congr'
    intro mem
    rw [f.valid.scalar _ f.valid.small d mem,
      show CausalChoice.taken (change l).code l.kind l.block d.1 = _ from
        f.branch _ f.valid.small d mem]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  by_cases eq : p.pc = gate l.kind a
  · rw [eq]
    simp only [destination,target f ha,f.valid.targets a ha]
    rfl
  simp [eq]

theorem node (f : Fault l) :
    (change l).graph[pc l.kind]? = some (.barrier (pc l.kind+1)) := by
  have sz := (getElem?_eq_some_iff.mp f.localPC).choose
  simp [change,patched,sz]

theorem moves (f : Fault l) : Move (change l) w p j ↔ Move l w p j := by
  have eq : WaveMachine.allowed (change l) w p j = WaveMachine.allowed l w p j := by
    unfold WaveMachine.allowed
    rw [samePC f]
    rfl
  unfold Move
  rw [eq]
  by_cases atSite : p.pc = pc l.kind
  · simp [atSite,node f,f.localPC,Exec.Edges]
  rw [(elsewhere atSite).2]

theorem halted (f : Fault l) : Halt (change l) p ↔ Halt l p := by
  unfold Halt
  by_cases atSite : p.pc = pc l.kind
  · simp [atSite,node f,f.localPC]
  rw [(elsewhere atSite).2]

theorem bypass (f : Fault l) (v : Valid l s) (hw : w ≠ 0) :
    (s w).pc ≠ pc l.kind := by
  obtain ⟨ha,lo,hi,_,off,_⟩ := bounds l.kind
  have test := f.visits (active l.kind (arm l.kind) l.block w)
  have live := (CausalPath.invariant test (.inl ha) (CausalK.base (v.1 w))).1
  rw [f.first,off w hw] at live
  simp [CausalPath.allowed] at live
  omega

theorem requiredVisit (f : Fault l) (v : Valid l s) (halt : Halt l (s 0)) :
    (s 0).hist.count (pc l.kind) = 1 := by
  obtain ⟨ha,lo,hi,on,_⟩ := bounds l.kind
  have test := f.visits (active l.kind (arm l.kind) l.block (0 : Wave))
  obtain ⟨live,_,cnt⟩ := CausalPath.invariant test (.inl ha) (CausalK.base (v.1 0))
  have last : stop l.kind (arm l.kind) ≤ (s 0).pc :=
    of_decide_eq_true (CausalPath.localRule test halt live).2
  rw [cnt _ lo hi,f.first]
  exact ite_eq_left (show active l.kind (arm l.kind) 0 (0:Wave) = true ∧ pc l.kind < (s 0).pc
    from ⟨on,by omega⟩)

-- Any mutant step is a legal original step. A release at the extra
-- site is impossible because wave 1 cannot even enter that region.
theorem erase (f : Fault l) (v : Valid l s) (step : WaveMachine.Step (change l) s u) :
    WaveMachine.Step l s u ∧ (u 0).hist.count (pc l.kind) = (s 0).hist.count (pc l.kind) := by
  cases step with
  | work w j go localOp =>
    have diff : (s w).pc ≠ pc l.kind := by
      intro eq
      rw [eq,(fetch f).1] at localOp
      contradiction
    rw [(elsewhere diff).1] at localOp
    refine ⟨.work w j ((moves f).mp go) localOp,?_⟩
    unfold single
    split
    · subst w; simp [advancePC,diff]
    rfl
  | release site dst bar atPC go =>
    have diff : site ≠ pc l.kind := by
      rw [← atPC 1]
      exact bypass f v (by decide)
    rw [(elsewhere diff).1] at bar
    refine ⟨.release site dst bar atPC (fun w => (moves f).mp (go w)),?_⟩
    simp [advancePC,atPC,diff]

theorem prefixOK (f : Fault l) (run : Run (change l) entry n s) :
    Valid l s ∧ (s 0).hist.count (pc l.kind) = 0 ∧ n ≤ spent s := by
  induction run with
  | here => exact ⟨⟨fun _ => .start,fun _ _ => rfl⟩,by simp [entry],by omega⟩
  | more _ step ih =>
    obtain ⟨st,eq⟩ := erase f ih.1 step
    exact ⟨preserve f.valid ih.1 st,eq.trans ih.2.1,by have := increases st; omega⟩

def Blocked (l : Launch) (s : State) :=
  ¬ Finished (change l) s ∧ (∀ u, ¬ WaveMachine.Step (change l) s u) ∧
    (s 0).pc = pc l.kind ∧ ∀ w : Wave, w ≠ 0 → (s w).pc ≠ pc l.kind

theorem noExit (f : Fault l) (run : Run (change l) entry n s) :
    ¬ Finished (change l) s := by
  intro halt
  obtain ⟨v,cnt,_⟩ := prefixOK f run
  have := requiredVisit f v ((halted f).mp (halt 0))
  omega

theorem locate (f : Fault l) (run : Run (change l) entry n s)
    (stuck : ∀ t, ¬ WaveMachine.Step (change l) s t) : Blocked l s := by
  have v := (prefixOK f run).1
  refine ⟨noExit f run,stuck,?_,fun _ hw => bypass f v hw⟩
  rcases WaveMachine.progress f.valid v with done|⟨t,step⟩
  · exact False.elim (noExit f run (fun w => (halted f).mpr (done w)))
  cases step with
  | work w j go op =>
    by_cases yes : (s w).pc = pc l.kind
    · have h : w = 0 := Classical.byContradiction (fun hw => bypass f v hw yes)
      rwa [← h]
    rw [← (elsewhere yes).1] at op
    exact False.elim (stuck _ (.work w j ((moves f).mpr go) op))
  | release site dst bar atPC go =>
    have diff : site ≠ pc l.kind := by
      rw [← atPC 1]
      exact bypass f v (by decide)
    rw [← (elsewhere diff).1] at bar
    exact False.elim (stuck _ (.release site dst bar atPC (fun w => (moves f).mpr (go w))))

#print axioms locate

theorem inevitable (f : Fault l) (run : Run (change l) entry n s) :
    ∃ d t, Run (change l) s d t ∧ Blocked l t := by
  suffices aux : ∀ k n s, Run (change l) entry n s → 127996 - n ≤ k →
      ∃ d t, Run (change l) s d t ∧ Blocked l t from aux _ n s run (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro n s r h
    refine ⟨_,_,.here,locate f r ?_⟩
    intro u step
    obtain ⟨v,_,le⟩ := prefixOK f (.more r step)
    have := upper f.valid v
    omega
  | succ k ih =>
    intro n s r h
    by_cases ok : ∃ u, WaveMachine.Step (change l) s u
    · obtain ⟨u,step⟩ := ok
      obtain ⟨d,t,tail,stop⟩ := ih _ _ (.more r step) (by omega)
      exact ⟨_,_,prepend step tail,stop⟩
    exact ⟨_,_,.here,locate f r fun u step => ok ⟨u,step⟩⟩

theorem pastLast (f : Fault l) (v : Valid l s) (eq : (s 0).pc = pc l.kind) (w : Wave) :
    passed l (s w) = required l := by
  rw [v.2 w 0]
  have checkOK := f.valid.ok
  simp only [CausalK.check,Bool.and_eq_true] at checkOK
  obtain ⟨ht,_,_,r,lab,pre⟩ := CausalK.invariant checkOK.1.2 (v.1 0)
  have last := f.last
  simp only [afterLast,List.all_eq_true,List.mem_range,beq_iff_eq] at last
  have full := last _ ht
  rw [eq,f.first] at lab
  rw [lab,Option.getD_some] at full
  rw [f.first,full,List.toList_toArray,List.take_length] at pre
  unfold required
  rw [f.first,← pre,List.filter_filter]
  have keep : (fun i => sync l i && CausalK.event l.code i) = sync l := by
    funext i
    unfold sync CausalK.event
    cases e : fst l.code i == 0xbf8a0000 <;> simp
  rw [keep]
  rfl

def Others (l : Launch) (s : State) := ∀ w : Wave, w ≠ 0 → Halt l (s w)

theorem retired (f : Fault l) (v : Valid l s) (blocked : Blocked l s) : Others l s := by
  intro w hw
  rcases nextPC f.valid (v.1 w) with done|⟨j,move⟩
  · exact done
  exfalso
  cases op : sync l (s w).pc with
  | false =>
    rw [← (elsewhere (bypass f v hw)).1] at op
    exact blocked.2.1 _ (.work w j ((moves f).mpr move) op)
  | true =>
    obtain ⟨ys,eq⟩ := waitingLog f.valid (v.1 w) move op
    rw [pastLast f v blocked.2.2.1 w] at eq
    have bad := congrArg List.length eq
    simp at bad

-- Change only the participation rule. If three waves have halted, the
-- remaining wave may pass a barrier alone. The binary stays modified.
inductive Relaxed (l : Launch) (s : State) : State → Prop
  | strict {u : State} : WaveMachine.Step l s u → Relaxed l s u
  | alone (j : Nat) (only : Others l s) (bar : sync l (s 0).pc = true)
      (go : Move l 0 (s 0) j) : Relaxed l s (single l s 0 j)

inductive Later (l : Launch) (s : State) : State → Prop
  | here : Later l s s
  | next {t u : State} : Later l s t → Relaxed l t u → Later l s u

theorem alternative (f : Fault l) (v : Valid l s) (blocked : Blocked l s) :
    ∃ t, Later (change l) s t ∧ Finished (change l) t := by
  have sim {n t} (run : Run l s n t) : Others l t ∧ Later (change l) s t := by
    induction run with
    | here => exact ⟨retired f v blocked,.here⟩
    | @more i u t _ step ih =>
      have only {w j} (go : Move l w (u w) j) : w = 0 := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨node,eq,e,_⟩ := go
        have halt := ih.1 w ne
        unfold Halt at halt
        rw [halt] at eq
        cases eq
        exact e
      cases step with
      | release site dst _ _ go =>
        exact False.elim ((by decide : (1:Wave) ≠ 0) (only (go 1)))
      | work w j go _ =>
        have h := only go
        subst w
        refine ⟨?_,.next ih.2 ?_⟩
        · intro w hw
          rw [single,ite_eq_right hw]
          exact ih.1 w hw
        have jump := (moves f).mpr go
        cases op : sync (change l) (u 0).pc with
        | false => exact .strict (.work 0 j jump op)
        | true => exact .alone j (fun w hw => (halted f).mpr (ih.1 w hw)) op jump
  obtain ⟨n,t,run,done⟩ := finish f.valid v
  exact ⟨t,(sim run).2,fun w => (halted f).mpr (done w)⟩

#print axioms alternative

def Deadlock (c : Code) (k : Kind) :=
  ∃ g, Sync.graph c = some g ∧ Sync.graph (edit c k) = some (patched g k) ∧
    let l := Launch.mk c g k 0
    sync l (pc k) = false ∧ sync (change l) (pc k) = true ∧
    (∃ n s, Run (change l) entry n s ∧ Blocked l s) ∧
    (¬ ∃ f : Nat → State, f 0 = entry ∧ ∀ i, WaveMachine.Step (change l) (f i) (f (i+1))) ∧
    ∀ n s, Run (change l) entry n s →
      n ≤ 127996 ∧ ¬ Finished (change l) s ∧
      ((∀ u, ¬ WaveMachine.Step (change l) s u) → Blocked l s ∧ Others (change l) s ∧
        ∃ t, Later (change l) s t ∧ Finished (change l) t) ∧
      ∃ d t, Run (change l) s d t ∧ Blocked l t

theorem certify {c k bs} (normal : WaveMachine.Certified c k bs)
    (good : check c k = true) : Deadlock c k := by
  obtain ⟨g,hg,all⟩ := normal
  simp only [check,hg,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    Option.any_eq_true,CausalChoice.evalAll,List.all_eq_true,List.mem_range] at good
  obtain ⟨⟨⟨⟨⟨⟨last,raw⟩,atPC⟩,graph⟩,branch⟩,yes⟩,no⟩ := good
  let l := Launch.mk c g k 0
  have f : Fault l := ⟨(all 0 (by cases k <;> decide)).1,rfl,last,raw,atPC,branch,by
    intro b; cases b <;> assumption⟩
  refine ⟨g,hg,graph,(fetch f).2,(fetch f).1,inevitable f .here,?_,?_⟩
  · rintro ⟨seq,first,next⟩
    have proof (i : Nat) : Run (change l) entry i (seq i) := by
      induction i with
      | zero => rw [first]; exact .here
      | succ n ih => exact .more ih (next n)
    obtain ⟨v,_,le⟩ := prefixOK f (proof 127997)
    have := upper f.valid v
    omega
  intro n s run
  obtain ⟨v,_,le⟩ := prefixOK f run
  refine ⟨Nat.le_trans le (upper f.valid v),noExit f run,?_,inevitable f run⟩
  intro stuck
  have stop := locate f run stuck
  exact ⟨stop,fun w hw => (halted f).mpr (retired f v stop w hw),alternative f v stop⟩

#print axioms certify

end Hcu.Attention.BarrierFault
