import Hcu.Check.MaskTrace

namespace Hcu.Attention.WaveMachine
open Raw CausalPath CausalK

-- Interleaved D128 workgroup. A local transition consults the current
-- instruction, scalar slice, counter and all lanes of this wave. It
-- does not take an itinerary, barrier count or next store as input.
abbrev Wave := Fin 4
structure Launch where
  code : Code
  graph : Sync.Graph
  kind : Kind
  block : Nat

structure Cursor where
  t : Nat
  pc : Nat
  hist : List Nat

abbrev State := Wave → Cursor
def entry : State := fun _ => ⟨0,0,[]⟩

variable {l : Launch} {w : Wave} {p : Cursor} {s u : State} {i j a n : Nat}

def bit (k : Kind) (a x t : Nat) :=
  decide (CausalTail.signed (MaskOperands.value x t (MaskOperands.row k a)) <
    CausalTail.signed (MaskOperands.value x t (MaskOperands.left k a)))

def waveBit (l : Launch) (w : Wave) (a : Nat) :=
  (List.range 64).any fun r => bit l.kind a l.block (64*w.val+r)

def destination (l : Launch) (i : Nat) : Option Nat := do
  let .edge _ d ← l.graph[i]? | none
  return d

-- At PC 1616 the row predicate is intersected with (v0 & 48) == 0.
-- This is a second comparison, executed before the BF16 mask restore.
def lseBit (x t : Nat) := bit .out 0 x t && (t &&& 48) == 0
def lseOpen (x : Nat) (w : Wave) := (List.range 64).any fun r => lseBit x (64*w.val+r)
def qIndex (t : Nat) := ((t >>> 2) &&& 48) ||| (t &&& 15)
def qLive (t : Nat) (alt snd : Bool) :=
  let limit := 129 - 128*alt.toNat
  if snd then !(decide (limit ≤ (qIndex t ||| 64))) else decide (qIndex t < limit)

def qOpen (w : Wave) (alt snd : Bool) :=
  (List.range 64).any fun r => qLive (64*w.val+r) alt snd

theorem qWave (w : Wave) : qOpen w = statOpen w.val := by
  funext a b
  suffices ∀ k : Wave, ∀ x y, qOpen k x y = statOpen k.val x y from this w a b
  decide +kernel

def lsePC (k : Kind) (x : Nat) (w : Wave) (i j : Nat) :=
  match k with
  | .out => i != 1616 || j == (if lseOpen x w then i+1 else 1636)
  | .dq => statGate (qOpen w) i j
  | .kv => true

theorem lseWave {x : Nat} (small : x < 3) (w : Wave) :
    lseOpen x w = active .out 0 x w := by
  suffices ∀ i : Fin 3, ∀ u : Wave, lseOpen i u = active .out 0 i u from this ⟨_,small⟩ w
  decide +kernel

def choosePC (l : Launch) (w : Wave) (p : Cursor) (j : Nat) :=
  MaskTrace.scalar l.code l.kind l.block p.pc j && lsePC l.kind l.block w p.pc j &&
  (List.range (groups l.kind)).all (fun a =>
    p.pc != gate l.kind a || (if waveBit l w a then j == p.pc+1 else destination l p.pc == some j))

def allowed (l : Launch) (w : Wave) (p : Cursor) (j : Nat) :=
  choosePC l w p j && match branch l.kind l.block p.t p.pc with
    | none => true
    | some taken => (j != p.pc+1) == taken

def Move (l : Launch) (w : Wave) (p : Cursor) (j : Nat) :=
  ∃ node, l.graph[p.pc]? = some node ∧ Exec.Edges node j ∧ allowed l w p j = true

def advancePC (l : Launch) (p : Cursor) (j : Nat) : Cursor :=
  ⟨tick l.kind p.t p.pc,j,p.pc::p.hist⟩

def sync (l : Launch) (pc : Nat) := fst l.code pc == 0xbf8a0000

def single (l : Launch) (s : State) (w : Wave) (j : Nat) : State :=
  fun v => if v = w then advancePC l (s w) j else s v

inductive Step (l : Launch) (s : State) : State → Prop
  | work (w : Wave) (j : Nat) (go : Move l w (s w) j) (localOp : sync l (s w).pc = false) :
      Step l s (single l s w j)
  | release (pc : Nat) (dst : Wave → Nat) (bar : sync l pc = true)
      (atPC : ∀ w, (s w).pc = pc) (go : ∀ w, Move l w (s w) (dst w)) :
      Step l s (fun w => advancePC l (s w) (dst w))

def Halt (l : Launch) (p : Cursor) := l.graph[p.pc]? = some .halt
def Finished (l : Launch) (s : State) := ∀ w, Halt l (s w)
def Path (l : Launch) (w : Wave) (p : Cursor) :=
  Trace l.graph l.kind l.block w p.t p.pc p.hist

structure Checked (l : Launch) : Prop where
  small : l.block < bound l.kind
  targets : ∀ a, a < groups l.kind →
    l.graph[gate l.kind a]? = some (.edge (gate l.kind a+1) (stop l.kind a))
  scalar : CausalChoice.agrees l.code l.kind
  cert : Contract l.code l.graph l.kind l.block
  ok : CausalK.check l.code l.graph l.kind l.block = true

theorem evalBit (h : Checked l) (w : Wave) (ha : a < groups l.kind) :
    waveBit l w a = CausalChoice.maskOpen l.kind a l.block w := by
  have hx := h.small
  have x : l.block < MaskOperands.width l.kind := by
    cases hk : l.kind <;> rw [hk] at hx <;> exact hx
  apply Bool.eq_iff_iff.mpr
  simp only [waveBit,CausalChoice.maskOpen,List.any_eq_true,List.mem_range]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  simp only [bit,MaskOperands.row,MaskOperands.formula ha x (by omega : 64*w.val+r < 256),
    MaskTrace.row,decide_eq_true_eq]

theorem refinePC (h : Checked l) (w : Wave) (p : Cursor) (j : Nat) :
    choosePC l w p j = permitted l.kind l.block w p.pc j := by
  rw [← CausalChoice.projects h.scalar h.small]
  have sideEq : lsePC l.kind l.block w p.pc j = side l.kind l.block w p.pc j := by
    have hx := h.small
    cases hk : l.kind <;> rw [hk] at hx
    · simp [lsePC,side,lseWave (x:=l.block) hx]
    · simp [lsePC,side,qWave]
    · rfl
  unfold choosePC MaskTrace.scalar CausalChoice.allows
  rw [sideEq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  by_cases eq : p.pc = gate l.kind a
  · rw [eq,evalBit h w ha]
    cases b : CausalChoice.maskOpen l.kind a l.block w <;>
      simp [destination,h.targets a ha] <;> exact eq_comm
  simp [eq]

theorem matchesStep (h : Checked l) (w : Wave) (p : Cursor) (j : Nat) :
    allowed l w p j = admits l.kind l.block w p.t p.pc j := by
  unfold allowed admits keep
  rw [refinePC h]
  unfold permitted
  generalize nonempty l.kind p.pc j = b
  cases b <;> simp only [Bool.false_and,Bool.and_false,Bool.true_and]
  exact Bool.and_comm _ _

theorem follow (h : Checked l) (path : Path l w p) (go : Move l w p j) :
    Path l w (advancePC l p j) := by
  obtain ⟨node,atPC,e,dec⟩ := go
  rw [matchesStep h] at dec
  obtain ⟨cnt,perm⟩ := (Bool.and_eq_true _ _).mp dec
  exact .next path atPC e perm cnt

theorem nextPC (h : Checked l) (path : Path l w p) :
    Halt l p ∨ ∃ j, Move l w p j := by
  have checkOK := h.ok
  simp only [CausalK.check,Bool.and_eq_true] at checkOK
  obtain ⟨ht,hi,_,r,lab,_⟩ := CausalK.invariant checkOK.1.2 path
  have ok := checkOK.2
  simp only [CausalK.progress,List.all_eq_true,List.mem_range] at ok
  have go := ok p.t ht p.pc hi
  rw [lab,getElem!_pos l.graph p.pc hi] at go
  have ready : enabled l.kind l.block w p.t p.pc l.graph[p.pc] = true := by
    have all : ∀ z, z < 4 → enabled l.kind l.block z p.t p.pc l.graph[p.pc] = true := by
      simpa using go
    exact all w w.isLt
  have node : l.graph[p.pc]? = some l.graph[p.pc] := getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  have goTo (j : Nat) (edge : Exec.Edges l.graph[p.pc] j)
      (perm : admits l.kind l.block w p.t p.pc j = true) : Move l w p j :=
    ⟨_,node,edge,(matchesStep h w p j).trans perm⟩
  cases eq : l.graph[p.pc] with
  | halt => exact .inl (node.trans (congrArg some eq))
  | barrier j =>
    rw [eq] at ready
    exact .inr ⟨j,goTo j (by rw [eq]; rfl) ready⟩
  | edge j u =>
    rw [eq] at ready
    rcases (Bool.or_eq_true _ _).mp ready with a|a
    · exact .inr ⟨j,goTo j (by rw [eq]; exact .inl rfl) a⟩
    · exact .inr ⟨u,goTo u (by rw [eq]; exact .inr rfl) a⟩

def passed (l : Launch) (p : Cursor) := p.hist.reverse.filter (sync l)
def required (l : Launch) := (expected l.code l.kind l.block).filter (sync l)

theorem finishedLog (h : Checked l) (path : Path l w p) (done : Halt l p) :
    passed l p = required l := by
  have ev := ((h.cert.2.2 _ _ _ _ w.isLt path).2.2.2 done).1
  unfold required
  rw [← ev,List.filter_filter]
  have eq : (fun pc => sync l pc && event l.code pc) = sync l := by
    funext pc
    unfold sync event
    cases e : fst l.code pc == 0xbf8a0000 <;> simp
  rw [eq]
  rfl

theorem waitingLog (h : Checked l) (path : Path l w p) (go : Move l w p j)
    (wait : sync l p.pc = true) :
    ∃ ys, required l = passed l p ++ p.pc :: ys := by
  obtain ⟨t,i,more,run,stop⟩ := (h.cert.2.2 _ _ _ _ w.isLt (follow h path go)).2.2.1
  have done := finishedLog (p:=⟨t,i,more++p.pc::p.hist⟩) (w:=w) h run stop
  refine ⟨more.reverse.filter (sync l),?_⟩
  rw [← done]
  simp [passed,List.filter_append,wait]

def Valid (l : Launch) (s : State) :=
  (∀ w, Path l w (s w)) ∧ ∀ a b, passed l (s a) = passed l (s b)

theorem preserve (h : Checked l) (v : Valid l s) (step : Step l s u) : Valid l u := by
  cases step with
  | work w j go localOp =>
    have same (a : Wave) : passed l (single l s w j a) = passed l (s a) := by
      unfold single
      split
      · subst a; simp [passed,advancePC,localOp]
      rfl
    refine ⟨?_,fun a b => (same a).trans ((v.2 a b).trans (same b).symm)⟩
    intro a
    unfold single
    split
    · subst a; exact follow h (v.1 w) go
    exact v.1 a
  | release pc dst bar atPC go =>
    refine ⟨fun a => follow h (v.1 a) (go a),?_⟩
    intro a b
    have eq := v.2 a b
    unfold passed at eq
    simp [passed,advancePC,atPC,eq]

theorem progress (h : Checked l) (v : Valid l s) :
    Finished l s ∨ ∃ u, Step l s u := by
  by_cases free : ∃ w j, Move l w (s w) j ∧ sync l (s w).pc = false
  · obtain ⟨w,j,go,op⟩ := free
    exact .inr ⟨_,.work w j go op⟩
  have stalled (w : Wave) (j : Nat) (go : Move l w (s w) j) : sync l (s w).pc = true :=
    by cases op : sync l (s w).pc with
      | true => rfl
      | false => exact False.elim (free ⟨w,j,go,op⟩)
  by_cases done : Finished l s
  · exact .inl done
  unfold Finished at done
  obtain ⟨a,notDone⟩ := Classical.not_forall.mp done
  obtain ⟨j,go⟩ := (nextPC h (v.1 a)).resolve_left notDone
  obtain ⟨ys,eq⟩ := waitingLog h (v.1 a) go (stalled a j go)
  have same (b : Wave) : (s b).pc = (s a).pc ∧ ∃ d, Move l b (s b) d := by
    have suffix := eq
    rw [v.2 a b] at suffix
    rcases nextPC h (v.1 b) with stop | ⟨d,g⟩
    · have bad := congrArg List.length ((finishedLog h (v.1 b) stop).trans suffix)
      simp at bad
    obtain ⟨zs,eq'⟩ := waitingLog h (v.1 b) g (stalled b d g)
    exact ⟨(List.cons.inj (List.append_cancel_left (eq'.symm.trans suffix))).1,d,g⟩
  let dst := fun b => Classical.choose (same b).2
  exact .inr ⟨_,.release _ dst (stalled a j go) (fun b => (same b).1)
    (fun b => Classical.choose_spec (same b).2)⟩

#print axioms progress

def spent (s : State) := (s 0).hist.length + (s 1).hist.length +
  (s 2).hist.length + (s 3).hist.length

theorem increases (step : Step l s u) : spent s < spent u := by
  cases step with
  | work w j go op =>
    have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
      exact (show ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) w
    rcases cases with rfl|rfl|rfl|rfl <;> simp [spent,single,advancePC] <;> omega
  | release =>
    simp only [spent,advancePC,List.length_cons]
    omega

theorem upper (h : Checked l) (v : Valid l s) : spent s ≤ 127996 := by
  have bound (w : Wave) : (s w).hist.length < 32000 := (h.cert.2.2 _ _ _ _ w.isLt (v.1 w)).1
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  unfold spent
  omega

inductive Run (l : Launch) (s : State) : Nat → State → Prop
  | here : Run l s 0 s
  | more {i u t} : Run l s i u → Step l u t → Run l s (i+1) t

theorem invariant (h : Checked l) (v : Valid l s) (r : Run l s n u) :
    Valid l u ∧ spent s + n ≤ spent u := by
  induction r with
  | here => exact ⟨v,by omega⟩
  | more _ step ih =>
    exact ⟨preserve h ih.1 step,by have := increases step; omega⟩

theorem prepend {t : State} (step : Step l s u) (r : Run l u n t) :
    Run l s (n+1) t := by
  induction r with
  | here => exact .more .here step
  | more _ move ih => exact .more ih move

theorem finish (h : Checked l) (v : Valid l s) : ∃ n u, Run l s n u ∧ Finished l u := by
  suffices aux : ∀ k t, Valid l t → 127996 - spent t ≤ k → ∃ n u, Run l t n u ∧ Finished l u from
    aux _ s v (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro t ok le
    rcases progress h ok with done|⟨u,step⟩
    · exact ⟨_,_,.here,done⟩
    have lt := increases step
    have limit := upper h (preserve h ok step)
    omega
  | succ k ih =>
    intro t ok le
    rcases progress h ok with done|⟨u,step⟩
    · exact ⟨_,_,.here,done⟩
    have lt := increases step
    obtain ⟨r,z,tail,done⟩ := ih u (preserve h ok step) (by omega)
    exact ⟨_,_,prepend step tail,done⟩

theorem stopped (done : Finished l s) : ¬ Step l s u := by
  have no (w : Wave) (j : Nat) (go : Move l w (s w) j) : False := by
    obtain ⟨node,eq,edge,_⟩ := go
    have halt := done w
    unfold Halt at halt
    rw [halt] at eq
    cases eq
    exact edge
  intro step
  cases step with
  | work w j go _ => exact no w j go
  | release pc dst _ _ go => exact no 0 _ (go 0)

theorem finite (h : Checked l) :
    ¬ ∃ f : Nat → State, f 0 = entry ∧ ∀ i, Step l (f i) (f (i+1)) := by
  rintro ⟨f,first,next⟩
  have run (i : Nat) : Run l entry i (f i) := by
    induction i with
    | zero => rw [first]; exact .here
    | succ i ih => exact .more ih (next i)
  obtain ⟨v,le⟩ := invariant (s:=entry) h ⟨fun _ => .start,fun _ _ => rfl⟩ (run 127997)
  have := upper h v
  omega

#print axioms finish
#print axioms finite

-- The branch mask used by the interleaver agrees with the lane state
-- under the one-instruction rules and ABI cuts. This implication is
-- separate from existence of a complete projected schedule.
def Agrees (l : Launch) :=
  ∀ a (w : Wave) xs (on : MaskTrace.Lanes), a < groups l.kind → WidePack.Arrive l.graph (gate l.kind a) xs →
    (∀ r, r < 64 → MaskOperands.Inputs l.code l.graph l.kind l.block (64*w.val+r) xs (on r)) →
    MaskTrace.anyLane on xs = waveBit l w a

def EndState (l : Launch) (bs : List WidePack.Group) (s : State) :=
  ∀ w : Wave, let p := s w
    Path l w p ∧ Halt l p ∧ passed l p = required l ∧
    p.hist.reverse.filter (event l.code) = expected l.code l.kind l.block ∧
    counts l.code (p.hist.reverse.filter (event l.code)) = totals l.kind l.block ∧
    ∀ a, a < groups l.kind → ∃ b, bs[a]? = some b ∧
      ∀ (slot : Nat) (r : Pack.Route), b.routes[slot]? = some r →
        p.hist.count r.store = (waveBit l w a).toNat

def Safe (l : Launch) (bs : List WidePack.Group) :=
  Agrees l ∧
  (∃ n s, Run l entry n s ∧ Finished l s) ∧
  (¬ ∃ f : Nat → State, f 0 = entry ∧ ∀ i, Step l (f i) (f (i+1))) ∧
  ∀ n s, Run l entry n s →
    Valid l s ∧ n ≤ 127996 ∧ (Finished l s ↔ ∀ u, ¬ Step l s u) ∧
    (∃ d t, Run l s d t ∧ Finished l t) ∧ (Finished l s → EndState l bs s)

def Certified (c : Code) (k : Kind) (bs : List WidePack.Group) :=
  ∃ g, Sync.graph c = some g ∧ ∀ x, x < bound k →
    let run := Launch.mk c g k x
    Checked run ∧ Safe run bs

theorem certify {c k bs} (ok : CausalK.accepts c k = true) (path : CausalPath.Certified c k bs)
    (choice : CausalChoice.Certified c k bs) (mask : MaskOperands.Exact c k) :
    Certified c k bs := by
  obtain ⟨_,g,hg,blocks⟩ := CausalK.certify ok choice
  obtain ⟨g',hg',_,_,arms⟩ := path
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  simp only [CausalK.accepts,hg,Bool.and_eq_true,Option.any_some,List.all_eq_true,List.mem_range] at ok
  refine ⟨g,hg,?_⟩
  intro x hx l
  have h : Checked l := by
    refine ⟨hx,?_,choice.1,(blocks x hx).1,ok.2 x hx⟩
    intro a ha
    obtain ⟨_,_,_,dst,_⟩ := arms a ha
    exact dst
  have init : Valid l entry := ⟨fun _ => .start,fun _ _ => rfl⟩
  refine ⟨h,?_,finish h init,finite h,?_⟩
  · intro a w xs on ha arr inp
    rw [evalBit h w ha]
    exact MaskTrace.value mask hg hx w.isLt ha arr inp
  intro n s run
  obtain ⟨v,le⟩ := invariant h init run
  have lim := upper h v
  refine ⟨v,by omega,⟨fun d _ => stopped d,?_⟩,finish h v,?_⟩
  · intro no
    rcases progress h v with done|⟨u,step⟩
    · exact done
    exact False.elim (no u step)
  intro done w p
  obtain ⟨seq,num⟩ := (h.cert.2.2 _ _ _ _ w.isLt (v.1 w)).2.2.2 (done w)
  refine ⟨v.1 w,done w,finishedLog h (v.1 w) (done w),seq,num,?_⟩
  intro a ha
  obtain ⟨b,lookup,_,all⟩ := ((blocks x hx).2 _ _ _ _ w.isLt (v.1 w) (done w)).2 a ha
  rw [evalBit h w ha]
  exact ⟨b,lookup,all⟩

#print axioms certify

end Hcu.Attention.WaveMachine
