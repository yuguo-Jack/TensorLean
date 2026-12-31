import Hcu.Check.QueryLink

namespace Hcu.Attention.KVLink
open Raw CausalSource CausalFlow WidePack LogitPath
open DeltaUse (Slot)
open QueryLink (live)

-- The fallthrough contains both polarities of v_cndmask, and
-- redundant selects. Save the last comparison bit before each use.
def tape (c : Code) (a : Bool) (d : Nat) : Option (Array (Option Bool)) := do
  let mut state := KVMask.init c a
  let h := KVMask.start a
  guard (c[h+2]? == some (if a then 0x68f7243a else 0x690f2640))
  state := KVMask.put state (if a then 123 else 135) (.pos 64)
  let mut out := #[]
  for i in [h+3:h+65] do
    out := out.push state.cc
    state ← KVMask.step a d state (← c[i]?)
  return out

def sample (a : Bool) (v : Array (Option Bool)) (pc cc : Nat) : Option Bool := do
  let j := KVMask.start a + 3
  guard (cc == 106 && j ≤ pc && pc < j+62)
  v[pc-j]?.join

def sentinel (a : Bool) (r : Nat) :=
  r == 256 + KVMask.negReg a || r == if a then 72 else 91

def detached (c : Code) (l : Reconverge.Labels) (p : Pred) (s : Slot) (k : Nat) :=
  let a := anchor false s
  let r := port c false s
  let root := (KVMask.start s.alt,k)
  let seen := visit c l p a r root
  seen.contains root && seen.toList.all fun key =>
    (pred p key.1).all fun i =>
      !(i == a && key.2 == 256+r) && LogitPath.valid c l a r seen key i

def branch (a : Bool) (i j : Nat) (skip : Bool) :=
  j != KVMask.start a + 65 || (i == KVMask.start a + 1) == skip

def route (c : Code) (l : Reconverge.Labels) (p : Pred) (s : Slot) (skip bit : Bool)
    (v : Array (Option Bool)) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, j, k =>
    if j == KVMask.start s.alt && sentinel s.alt k then !bit else
    (pred p j).all fun i =>
      if i == anchor false s then k == 256+port c false s && bit
      else if !(branch s.alt i j skip) then true
      else match decode c l i k with
      | .reject | .mask => false
      | .copy r => route c l p s skip bit v fuel i r
      | .select cc x y =>
        (sample s.alt v i cc).any fun b =>
          route c l p s skip bit v fuel i (if b then y else x)

def testAt (c : Code) (l : Reconverge.Labels) (p : Pred) (s : Slot) (f : Flow) (d : Nat) :=
  (tape c s.alt d).any fun v =>
    route c l p s false (decide (d ≤ 16*s.comp+s.group)) v 240 f.affine (256+f.score)

def perSlot (c : Code) (l : Reconverge.Labels) (p : Pred) (s : Slot) (f : Flow) :=
  LogitPath.terminal c l (anchor false s) (port c false s) &&
  detached c l p s (256+KVMask.negReg s.alt) &&
  detached c l p s (if s.alt then 72 else 91) &&
  route c l p s true true #[] 240 f.affine (256+f.score) &&
  (List.range 192).all (testAt c l p s f)

def check (c : Code) (l : Reconverge.Labels) (fs : List Flow) :=
  (Sync.graph c).any fun g =>
    let p := parents g
    CausalSource.covers p g &&
    fs.all fun f => (DeltaUse.slots false).all fun s =>
      !same c false fs f s || perSlot c l p s f

variable {c : Code} {l : Reconverge.Labels} {p : Pred} {g : Sync.Graph}
    {s : Slot} {pc k : Nat} {ys : Hist} {out : Result} {flags : Flags}
    {skip bit : Bool} {v : Array (Option Bool)}

theorem negative (edges : Covers p g) (ok : detached c l p s k = true)
    (path : Arrive g (KVMask.start s.alt) ys)
    (link : Follows c l flags (anchor false s) (port c false s) ys k out) :
    live out = false := by
  let a := anchor false s
  let r := port c false s
  let seen := visit c l p a r (KVMask.start s.alt,k)
  change (seen.contains (KVMask.start s.alt,k) && seen.toList.all fun key =>
    (pred p key.1).all fun i => !(i == a && key.2 == 256+r) &&
      LogitPath.valid c l a r seen key i) = true at ok
  simp only [Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList,
    Std.HashSet.contains_iff_mem,Bool.not_eq_true'] at ok
  suffices aux : ∀ j h reg x, Arrive g j h → Follows c l flags a r h reg x →
      (j,reg) ∈ seen → live x = false from aux _ _ _ _ path link ok.1
  intro j h reg x arr tr
  induction tr generalizing j with
  | product =>
    intro mem
    cases arr with
    | next prior node edge =>
      have bad := (ok.2 _ mem _ (edges _ _ _ node edge)).1
      simp at bad
  | masked => intros; rfl
  | @copy i xs d src result step older ih =>
    intro mem
    cases arr with
    | next prior node edge =>
      obtain ⟨no,h⟩ := ok.2 _ mem _ (edges _ _ _ node edge)
      simp only [LogitPath.valid,no,Bool.false_eq_true,↓reduceIte,step,
        Std.HashSet.contains_iff_mem] at h
      exact ih i prior h
  | @select i xs d cc lo hi result step older ih =>
    intro mem
    cases arr with
    | next prior node edge =>
      obtain ⟨no,h⟩ := ok.2 _ mem _ (edges _ _ _ node edge)
      simp only [LogitPath.valid,no,Bool.false_eq_true,↓reduceIte,step,
        Std.HashSet.contains_iff_mem,Bool.and_eq_true] at h
      apply ih i prior
      split
      · exact h.2
      · exact h.1

def Local (c : Code) (l : Reconverge.Labels) (a : Bool) (skip : Bool)
    (v : Array (Option Bool)) (flags : Flags) (stop : Nat) : Nat → Hist → Prop
  | _, [] => True
  | j, i::xs =>
    if i = stop then True else
      branch a i j skip = true ∧
      (∀ r cc x y b, decode c l i r = .select cc x y → sample a v i cc = some b →
        flags xs cc = b) ∧ Local c l a skip v flags stop i xs

theorem sound (edges : Covers p g)
    (neg : ∀ r, sentinel s.alt r = true → detached c l p s r = true)
    (terminal : decode c l (anchor false s) (256+port c false s) = .reject)
    {fuel : Nat} (ok : route c l p s skip bit v fuel pc k = true)
    (path : Arrive g pc ys) (link : Follows c l flags (anchor false s) (port c false s) ys k out)
    (facts : Local c l s.alt skip v flags (anchor false s) pc ys) : live out = bit := by
  induction fuel generalizing pc k ys out with
  | zero => contradiction
  | succ fuel ih =>
    rw [route] at ok
    split at ok
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,tag⟩ := h
      simp only [Bool.not_eq_true'] at ok
      rw [negative edges (neg _ tag) path link,ok]
    next =>
      cases path with
      | start => cases link
      | @next i _ n xs prior node edge =>
        have good := List.all_eq_true.mp ok i (edges i _ n node edge)
        by_cases done : i = anchor false s
        · simp [done] at good
          obtain ⟨rfl,h⟩ := good
          subst i
          cases link with
          | product => exact h.symm
          | masked eq | copy eq _ | select eq _ => rw [terminal] at eq; contradiction
        simp only [Local,done,↓reduceIte] at facts
        obtain ⟨gate,cc,rest⟩ := facts
        simp only [beq_iff_eq,done,gate,Bool.not_true,Bool.false_eq_true,↓reduceIte] at good
        cases link with
        | product => contradiction
        | masked eq => simp [eq] at good
        | copy eq older =>
          simp only [eq] at good
          exact ih good prior older rest
        | @select _ _ r predReg x y o eq older =>
          cases h : sample s.alt v i predReg with
          | none => simp [eq,h] at good
          | some b =>
            simp only [eq,h,Option.any_some] at good
            rw [cc _ _ _ _ _ eq h] at older
            exact ih good prior older rest

variable {f : Flow} {fs : List Flow} {n t x : Nat} {qs : List Chain} {view : Accumulator.View}

def active (s : Slot) (x n t : Nat) :=
  decide (KVMask.key s x t ≤ KVMask.query s n t)

def observe (c : Code) (a : Bool) (x n t : Nat) : Option (Bool × Array (Option Bool)) := do
  let (u,d,b,lo,k) ← KVMask.inputs c a x n t
  guard (u == d+64)
  if b ≤ d then return (true,#[])
  return (false, ← tape c a (k-(d+lo)))

theorem select (ok : check c l fs = true) (raw : KVMask.checked c = true)
    (graph : Sync.graph c = some g)
    (hs : s ∈ DeltaUse.slots false) (hf : f ∈ fs) (sameSlot : same c false fs f s = true)
    (hx : x < 2) (hn : n < KVStats.steps x s.alt) (ht : t < 256)
    (path : Arrive g f.affine ys)
    (link : Follows c l flags (anchor false s) (port c false s) ys (256+f.score) out) :
    ∃ skip v, observe c s.alt x n t = some (skip,v) ∧
      (Local c l s.alt skip v flags (anchor false s) f.affine ys → live out = active s x n t) := by
  simp only [check,graph,Option.any_some,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨edges,each⟩ := ok
  have per := each f hf s hs
  simp only [sameSlot,Bool.not_true,Bool.false_or,perSlot,Bool.and_eq_true] at per
  obtain ⟨⟨⟨⟨last,vg⟩,sg⟩,skip⟩,compare⟩ := per
  have neg : ∀ r, sentinel s.alt r = true → detached c l (parents g) s r = true := by
    intro r hit
    simp only [sentinel,Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with rfl|rfl
    · exact vg
    · exact sg
  have term : decode c l (anchor false s) (256+port c false s) = .reject := by
    unfold LogitPath.terminal at last
    split at last <;> first | assumption | contradiction
  simp only [KVMask.checked,List.all_eq_true,List.mem_range,beq_iff_eq] at raw
  have inp := raw s.alt (by cases s.alt <;> simp) x hx n hn t ht
  have app {X Y : Type} (v : X) (f : X → Option Y) : (some v >>= f) = f v := rfl
  simp only [observe,inp,app,beq_self_eq_true,guard,↓reduceIte,pure_bind]
  obtain ⟨row,lim⟩ := KVMask.range (s:=s) hx ht
  split
  next bypass =>
    have yes : active s x n t = true := by
      apply decide_eq_true
      unfold KVMask.key KVMask.query KVStats.row
      omega
    rw [yes]
    exact ⟨true,#[],rfl,sound (covered edges) neg term skip path link⟩
  next =>
    let d := KVMask.key s x t - (KVStats.tile n+KVHead.low t)
    have eq : active s x n t = decide (d ≤ 16*s.comp+s.group) := by
      unfold active d KVMask.query KVStats.row
      simp only [decide_eq_decide]
      omega
    have hit := List.all_eq_true.mp compare d (List.mem_range.mpr (by unfold d; omega))
    cases tr : tape c s.alt d with
    | none => simp [testAt,tr] at hit
    | some v =>
      simp only [testAt,tr,Option.any_some] at hit
      rw [eq]
      refine ⟨false,v,?_,sound (covered edges) neg term hit path link⟩
      change (tape c s.alt d >>= fun a => some (false,a)) = _
      rw [tr]; rfl

def Checked (c : Code) (l : Reconverge.Labels) (view : Accumulator.View) (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs,
    ∃ s ∈ DeltaUse.slots false, same c false fs f s = true ∧
      ∀ x n t, x < 2 → n < KVStats.steps x s.alt → t < 256 →
      ∀ ys, Accumulator.Path g view false f.affine ys → ∀ flags,
        let a := anchor false s
        let r := port c false s
        ∃ skip v out, observe c s.alt x n t = some (skip,v) ∧
          Follows c l flags a r ys (256+f.score) out ∧
          LogitPath.replay c l flags a r ys (256+f.score) = some out ∧ Outcome c l g f ys flags a r out ∧
          (Local c l s.alt skip v flags a f.affine ys →
            live out = active s x n t ∧
            KVMask.project c s x n t = some (if live out then .score r else .neg))

theorem certify (ok : check c l fs = true) (raw : KVMask.checked c = true)
    (cert : KVMask.Certificate c)
    (flow : LogitPath.Checked c l false view qs fs) : Checked c l view fs := by
  intro g graph f hf
  obtain ⟨s,hs,sameSlot,_,pick⟩ := flow g graph f hf
  refine ⟨s,hs,sameSlot,?_⟩
  intro x n t hx hn ht ys path flags a r
  obtain ⟨out,link,replay,_,outcome⟩ := pick ys path flags
  obtain ⟨skip,v,hw,choose⟩ := select ok raw graph hs hf sameSlot hx hn ht path.1 link
  refine ⟨skip,v,out,hw,link,replay,outcome,?_⟩
  intro localFacts
  refine ⟨choose localFacts,?_⟩
  rw [choose localFacts,cert.1 s hs x t n hx ht hn]
  simp only [active,decide_eq_true_eq,r]

#print axioms certify

end Hcu.Attention.KVLink
