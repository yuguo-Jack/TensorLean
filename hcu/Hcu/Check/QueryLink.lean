import Hcu.Check.QueryPanel
namespace Hcu.Attention.QueryLink
open Raw CausalSource CausalFlow WidePack LogitPath
open DeltaUse (Slot)

-- The result tag discriminates literal -Inf from finite provenance.
def live : Result → Bool
  | .matrix _ => true
  | .masked .. => false

def sentinel (c : Code) (l : Reconverge.Labels) (g : Sync.Graph) :=
  (List.range g.size).all fun i =>
    match decode c l i 485 with
    | .copy k => k == 485
    | .select .. => false
    | _ => true

-- Read the predicate before this particular use, not at the end of
-- the mask block. A later VCC overwrite cannot justify the selection.
def sample (c : Code) (a : Bool) (pc cc : Nat) : Option QueryMask.Cut := do
  let first := QueryMask.start a
  guard (first ≤ pc && pc < first+105)
  let mut s := QueryMask.init c a
  for i in [first:pc] do
    s ← QueryMask.step a s (← c[i]?)
  QueryMask.flag s cc

def branch (a : Bool) (i j : Nat) (skip : Bool) :=
  i+1 != QueryMask.start a || (j != i+1) == skip

-- Local semantics on the current interval only. Earlier instances of
-- the same PC may have different counters and different predicate bits.
def Local (c : Code) (l : Reconverge.Labels) (a : Bool) (u : QueryMask.Inputs) (flags : Flags) (stop : Nat) :
    Nat → Hist → Prop
  | _, [] => True
  | j, i::xs =>
    if i = stop then True else
      branch a i j u.bypass = true ∧
      (∀ k cc x y w, decode c l i k = .select cc x y → sample c a i cc = some w → flags xs cc = decide (QueryMask.holds u w)) ∧
      Local c l a u flags stop i xs

def route (c : Code) (l : Reconverge.Labels) (p : Pred) (s : Slot) (skip bit : Bool) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, j, k =>
    if k == 485 then !bit else
    (pred p j).all fun i =>
      if i == anchor true s then k == 256+port c true s && bit
      else if !(branch s.alt i j skip) then true
      else match decode c l i k with
      | .reject | .mask => false
      | .copy r => route c l p s skip bit fuel i r
      | .select cc x y =>
        decide (sample c s.alt i cc = some (QueryMask.expected s)) &&
        route c l p s skip bit fuel i (if bit then y else x)

def perSlot (c : Code) (l : Reconverge.Labels) (p : Pred) (s : Slot) (f : Flow) :=
  let go := fun skip bit => route c l p s skip bit 192 f.affine (256+f.score)
  LogitPath.terminal c l (anchor true s) (port c true s) &&
    port c true s != 229 && go false true && go false false && go true true

def check (c : Code) (l : Reconverge.Labels) (fs : List Flow) :=
  (Sync.graph c).any fun g =>
    let p := parents g
    CausalSource.covers p g && sentinel c l g &&
    fs.all fun f => (DeltaUse.slots true).all fun s =>
      !same c true fs f s || perSlot c l p s f

variable {c : Code} {l : Reconverge.Labels} {p : Pred} {g : Sync.Graph}
    {s : Slot} {pc k : Nat} {ys : Hist} {out : Result} {flags : Flags}
    {u : QueryMask.Inputs} {bit : Bool}

theorem never (ok : sentinel c l g = true) (diff : port c true s ≠ 229)
    (path : Arrive g pc ys) (link : Follows c l flags (anchor true s) (port c true s) ys k out)
    (hk : k = 485) : live out = false := by
  simp only [sentinel,List.all_eq_true,List.mem_range] at ok
  induction link generalizing pc with
  | product => exfalso; omega
  | masked => rfl
  | @copy i xs r src result step older ih =>
    cases path with
    | next prior node _ =>
      have h := ok i (getElem?_eq_some_iff.mp node).choose
      subst r
      simp [step] at h
      exact ih prior h
  | @select i xs r cc lo hi result step older ih =>
    cases path with
    | next prior node _ =>
      have h := ok i (getElem?_eq_some_iff.mp node).choose
      subst r
      simp [step] at h

theorem sound (edges : Covers p g) (neg : sentinel c l g = true)
    (diff : port c true s ≠ 229) (test : bit = decide (QueryMask.holds u (QueryMask.expected s)))
    (terminal : decode c l (anchor true s) (256+port c true s) = .reject)
    {fuel : Nat} (ok : route c l p s u.bypass bit fuel pc k = true)
    (path : Arrive g pc ys) (link : Follows c l flags (anchor true s) (port c true s) ys k out)
    (facts : Local c l s.alt u flags (anchor true s) pc ys) : live out = bit := by
  induction fuel generalizing pc k ys out with
  | zero => contradiction
  | succ fuel ih =>
    rw [route] at ok
    by_cases isNeg : k = 485
    · simp [isNeg] at ok
      rw [never neg diff path link isNeg,ok]
    simp only [beq_iff_eq,isNeg,↓reduceIte,List.all_eq_true] at ok
    cases path with
    | start => cases link
    | @next i j n xs prior node edge =>
      have good := ok i (edges i _ n node edge)
      by_cases done : i = anchor true s
      · simp [done] at good
        obtain ⟨rfl,h⟩ := good
        subst i
        cases link with
        | product => exact h.symm
        | masked eq | copy eq _ | select eq _ => rw [terminal] at eq; contradiction
      simp only [Local,done,↓reduceIte] at facts
      obtain ⟨gate,cc,rest⟩ := facts
      simp only [done,gate,Bool.not_true,Bool.false_eq_true,↓reduceIte] at good
      cases link with
      | product => contradiction
      | masked eq => simp [eq] at good
      | copy eq older =>
        simp only [eq] at good
        exact ih good prior older rest
      | @select _ _ r predReg x y o eq older =>
        simp only [eq,Bool.and_eq_true,decide_eq_true_eq] at good
        have sel := cc _ _ _ _ _ eq good.1
        rw [← test] at sel
        rw [sel] at older
        exact ih good.2 prior older rest

variable {f : Flow} {fs : List Flow} {n t : Nat} {qs : List Chain} {view : Accumulator.View}

def active (s : Slot) (n t : Nat) :=
  decide (QueryMask.key s n t < 129 ∧ QueryMask.key s n t ≤ QueryMask.query s t)

theorem select (ok : check c l fs = true) (raw : QueryMask.check c = true)
    (graph : Sync.graph c = some g)
    (hs : s ∈ DeltaUse.slots true) (hf : f ∈ fs) (sameSlot : same c true fs f s = true)
    (hn : n < QueryMask.trips s.alt) (ht : t < 256)
    (path : Arrive g f.affine ys)
    (link : Follows c l flags (anchor true s) (port c true s) ys (256+f.score) out) :
    ∃ w, QueryMask.inputs c s.alt n t = some w ∧
      (Local c l s.alt w flags (anchor true s) f.affine ys → live out = active s n t) := by
  simp only [check,graph,Option.any_some,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨edges,neg⟩,each⟩ := ok
  have per := each f hf s hs
  simp only [sameSlot,Bool.not_true,Bool.false_or,perSlot,Bool.and_eq_true,bne_iff_ne] at per
  obtain ⟨⟨⟨⟨last,diff⟩,yes⟩,no⟩,skip⟩ := per
  have term : decode c l (anchor true s) (256+port c true s) = .reject := by
    unfold LogitPath.terminal at last
    split at last <;> first | assumption | contradiction
  have exactInputs := List.all_eq_true.mp raw s.alt (by cases s.alt <;> simp)
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at exactInputs
  refine ⟨QueryMask.standard s.alt n t,exactInputs.2 n hn t ht,?_⟩
  intro actual
  obtain ⟨bypass,visible⟩ := QueryMask.visibility hs hn ht
  have test : active s n t = decide
      (QueryMask.holds (QueryMask.standard s.alt n t) (QueryMask.expected s)) := by
    simp only [active,visible]
  apply sound (covered edges) neg diff test term (fuel:=192) _ path link actual
  by_cases b : (QueryMask.standard s.alt n t).bypass = true
  · have hit : active s n t = true := decide_eq_true (bypass b)
    rw [b,hit]
    exact skip
  · rw [Bool.eq_false_iff.mpr b]
    cases active s n t
    · exact no
    · exact yes

def Checked (c : Code) (l : Reconverge.Labels) (view : Accumulator.View) (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs,
    ∃ s ∈ DeltaUse.slots true, same c true fs f s = true ∧
      ∀ n t, n < QueryMask.trips s.alt → t < 256 →
      ∀ ys, Accumulator.Path g view false f.affine ys → ∀ flags,
        let a := anchor true s
        let r := port c true s
        ∃ w out, QueryMask.inputs c s.alt n t = some w ∧
          Follows c l flags a r ys (256+f.score) out ∧
          LogitPath.replay c l flags a r ys (256+f.score) = some out ∧ Outcome c l g f ys flags a r out ∧
          (Local c l s.alt w flags a f.affine ys →
            live out = active s n t ∧
            QueryMask.project c s n t = some (if live out then .score r else .neg))

theorem certify (ok : check c l fs = true) (raw : QueryMask.check c = true)
    (flow : LogitPath.Checked c l true view qs fs) : Checked c l view fs := by
  intro g graph f hf
  obtain ⟨s,hs,sameSlot,_,pick⟩ := flow g graph f hf
  refine ⟨s,hs,sameSlot,?_⟩
  intro n t hn ht ys path flags a r
  obtain ⟨out,link,replay,_,outcome⟩ := pick ys path flags
  obtain ⟨w,hw,choose⟩ := select ok raw graph hs hf sameSlot hn ht path.1 link
  refine ⟨w,out,hw,link,replay,outcome,?_⟩
  intro localFacts
  refine ⟨choose localFacts,?_⟩
  rw [choose localFacts,QueryMask.exact raw hs hn ht]
  simp only [active,decide_eq_true_eq,r]

#print axioms certify

-- Swap the operands of v_cndmask at PC 972. Both sources remain
-- legal and graph and reachability checks alone cannot distinguish
-- the edit. Evaluate the same fallthrough segment in two iterations.
def swap (c : Code) := c.setIfInBounds 972 (131072*169+512*229+256+15)

def history := (List.range' 780 (1035-780)).reverse

def contiguous (g : Sync.Graph) :=
  history.all fun i =>
    match g[i]? with
    | some (.edge j k) => i+1 == j || i+1 == k
    | some (.barrier j) => i+1 == j
    | _ => false

-- Partial predicate evaluation. An unknown predicate cannot stand
-- in for false. Count the one selection used by this window.
def probe (c : Code) (l : Reconverge.Labels) (u : QueryMask.Inputs) :
    Hist → Nat → Option (Bool × List Nat)
  | [], _ => none
  | i::rest, r => do
    if i == 912 && r == 256+169 then return (true,[])
    match decode c l i r with
    | .reject => none
    | .mask => return (false,[])
    | .copy d => probe c l u rest d
    | .select cc x y =>
      let cut ← sample c false i cc
      let (answer,pcs) ← probe c l u rest (if QueryMask.holds u cut then y else x)
      return (answer,i::pcs)

def observed (c : Code) (l : Reconverge.Labels) (n : Nat) : Option Bool := do
  let u ← QueryMask.inputs c false n 0
  guard (!u.bypass)
  let (answer,pcs) ← probe c l u history (256+169)
  guard (pcs == [972])
  return answer

-- Whenever a predicate is consulted on this segment, it must
-- correspond to the decoded comparison at that same PC.
def AtUse (c : Code) (l : Reconverge.Labels) (u : QueryMask.Inputs) (flags : Flags) :
    Hist → Prop
  | [] => True
  | i::xs =>
    (∀ r cc x y w, decode c l i r = .select cc x y → sample c false i cc = some w →
      flags xs cc = decide (QueryMask.holds u w)) ∧ AtUse c l u flags xs


-- This local witness is independent of the data operands and of the
-- desired outcome. Every finite segment admits a predicate file.
theorem extend {other : Flags} (old : AtUse c l u flags ys)
    (same : ∀ xs : Hist, xs.length < ys.length → ∀ r, other xs r = flags xs r) :
    AtUse c l u other ys := by
  induction ys with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨hit,rest⟩ := old
    refine ⟨?_,ih rest (fun a ha => same a (by simp; omega))⟩
    intro r cc a b w op cut
    rw [same xs (by simp)]
    exact hit r cc a b w op cut

theorem inhabitedAt (c : Code) (l : Reconverge.Labels) (u : QueryMask.Inputs)
    (ys : Hist) : ∃ flags, AtUse c l u flags ys := by
  induction ys with
  | nil => exact ⟨fun _ _ => false,trivial⟩
  | cons i xs ih =>
    obtain ⟨old,ok⟩ := ih
    let newer : Flags := fun y cc => if y.length < xs.length then old y cc
      else (sample c false i cc).any fun w => decide (QueryMask.holds u w)
    refine ⟨newer,?_,extend ok (fun a ha r => by simp [newer,ha])⟩
    intro r cc a b w op cut
    simp [newer,cut]

#print axioms inhabitedAt

theorem implements {b : Bool} {pcs : List Nat}
    (hit : probe c l u ys k = some (b,pcs)) (seen : AtUse c l u flags ys) :
    ∃ out, Follows c l flags 912 169 ys k out ∧ live out = b := by
  induction ys generalizing k pcs with
  | nil => contradiction
  | cons i xs ih =>
    rw [probe] at hit
    split at hit
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp at hit
      exact ⟨_,.product,hit.1.symm⟩
    next =>
      obtain ⟨snapshot,older⟩ := seen
      cases op : decode c l i k with
      | reject => simp [op] at hit
      | mask =>
        simp [op] at hit
        exact ⟨_,.masked op,hit.1.symm⟩
      | copy d =>
        simp only [op] at hit
        obtain ⟨v,h,e⟩ := ih hit older
        exact ⟨_,.copy op h,e⟩
      | select cc x y =>
        cases cut : sample c false i cc with
        | none => simp [op,cut] at hit
        | some w =>
          cases sub : probe c l u xs (if QueryMask.holds u w then y else x) with
          | none => simp [op,cut,sub] at hit
          | some val =>
            obtain ⟨v,ps⟩ := val
            simp [op,cut,sub] at hit
            obtain rfl := hit.1
            obtain ⟨r,h,e⟩ := ih sub older
            refine ⟨_,.select op ?_,e⟩
            rw [snapshot _ _ _ _ _ op cut]
            simpa only [decide_eq_true_eq] using h

#print axioms implements

def mutation (c : Code) (l : Reconverge.Labels) (fs : List Flow) :=
  let m := swap c
  c[972]? == some 0x01521fe5 && Sync.graph m == Sync.graph c &&
    (Sync.graph c).any contiguous &&
    decide (sample c false 972 106 = some ⟨222,0⟩) &&
    decide (sample m false 972 106 = some ⟨222,0⟩) &&
    observed c l 1 == some true && observed m l 1 == some false &&
    observed c l 0 == some false && observed m l 0 == some true &&
    (Sync.graph c).any fun g =>
      fs.any fun f => f.affine == 1035 && f.score == 169 &&
        same c true fs f QueryMask.first &&
        closed c l (parents g) 912 169 f && closed m l (parents g) 912 169 f &&
        !perSlot m l (parents g) QueryMask.first f

def Shows (c : Code) (l : Reconverge.Labels) (n : Nat) (b : Bool) :=
  ∃ u, QueryMask.inputs c false n 0 = some u ∧ u.bypass = false ∧
    probe c l u history (256+169) = some (b,[972]) ∧
    ∀ flags, AtUse c l u flags history →
      ∃ out, Follows c l flags 912 169 history (256+169) out ∧ live out = b

theorem shows {b} (hit : observed c l n = some b) : Shows c l n b := by
  cases input : QueryMask.inputs c false n 0 with
  | none => simp [observed,input] at hit
  | some w =>
    cases skip : w.bypass with
    | true => simp [observed,input,skip,guard] at hit; contradiction
    | false =>
      cases found : probe c l w history (256+169) with
      | none => simp [observed,input,skip,found,guard] at hit
      | some val =>
        obtain ⟨v,ps⟩ := val
        by_cases eq : ps = [972]
        · subst ps
          simp [observed,input,skip,found,guard] at hit
          subst v
          exact ⟨w,input,skip,found,fun _ h => implements found h⟩
        · simp [observed,input,skip,found,guard,eq] at hit
          change (none : Option Bool) = some b at hit
          cases hit

def Fault (c : Code) (l : Reconverge.Labels) (fs : List Flow) :=
  Sync.graph (swap c) = Sync.graph c ∧
    (∃ g, Sync.graph c = some g ∧ contiguous g = true ∧
      ∃ f ∈ fs, f.affine = 1035 ∧ f.score = 169 ∧ same c true fs f QueryMask.first = true ∧
        closed c l (parents g) 912 169 f = true ∧ closed (swap c) l (parents g) 912 169 f = true ∧
        perSlot (swap c) l (parents g) QueryMask.first f = false) ∧
    sample c false 972 106 = some ⟨222,0⟩ ∧ sample (swap c) false 972 106 = some ⟨222,0⟩ ∧
    active QueryMask.first 1 0 = true ∧ Shows c l 1 true ∧ Shows (swap c) l 1 false ∧
    active QueryMask.first 0 0 = false ∧ Shows c l 0 false ∧ Shows (swap c) l 0 true

theorem fault (ok : mutation c l fs = true) : Fault c l fs := by
  simp only [mutation,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,graph⟩,path⟩,old⟩,new⟩,a⟩,b⟩,d⟩,e⟩,joined⟩ := ok
  refine ⟨graph,?_,old,new,rfl,shows a,shows b,rfl,shows d,shows e⟩
  cases eq : Sync.graph c with
  | none => simp [eq] at path
  | some g =>
    simp only [eq,Option.any_some,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at joined path
    obtain ⟨f,hf,⟨⟨⟨⟨⟨pc,reg⟩,matchSlot⟩,one⟩,two⟩,failed⟩⟩ := joined
    exact ⟨g,rfl,path,f,hf,pc,reg,matchSlot,one,two,failed⟩

#print axioms fault

end Hcu.Attention.QueryLink
