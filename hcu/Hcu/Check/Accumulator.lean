import Hcu.Check.DynamicChain

namespace Hcu.Attention.Accumulator
open Raw CausalSource CausalFlow DynamicChain WidePack

-- Decode a single backward dependency. Registers 0..103 are SGPRs,
-- 256..511 are VGPRs. A region ends at a prior chain, NOT at an
-- arbitrary MMAC. Follow the first input of packed rescaling.
inductive Action where
  | zero
  | copy (r : Nat)
  | scale (r factor : Nat)
  | matrix (base : Nat)
  | reject
  deriving BEq, DecidableEq, Repr, Inhabited

def move (a d : Nat) : Action :=
  if a == 128 then .zero
  else if a+d < 104 || (256 ≤ a && a+d < 512) then .copy (a+d)
  else .reject

def decode (c : Code) (l : Reconverge.Labels) (i r : Nat) : Action := Id.run do
  let w := fst c i
  let v := w/2^17%256
  let d := w%256
  if r < 104 then
    if w/256 == 0xbe8000+256*r && c[i]? == some w then return move (w%256) 0
    if CausalTail.protectedReg c i r then return .copy r
    if d < 104 && d%2 == 0 && w == 0xbe802100+65537*d && (r < d || d+2 ≤ r) then
      return .copy r
    return .reject
  if r < 256 || 512 ≤ r then return .reject
  let full := decide (Reconverge.label l i = .full)
  if w/2^25 == 63 && [1,56].contains (w/512%256) && 256+v ≤ r &&
      r < 256+v+(if w/512%256 == 1 then 1 else 2) then
    if !full || c[i]? != some w then return .reject
    return move (w%512) (r-(256+v))
  -- V_READLANE uses a vector source and only writes an SGPR.
  if w/256 == 0xd28900 && d < 104 && c[i]?.any (radix ≤ ·) then return .copy r
  if w/2^25 == 5 && 256+v == r then
    if !full || w%512 < 256 || c[i]? != some w then return .reject
    return .scale (256+w/512%256) (w%512)
  if w/256 == 0xd39540 && 256+d ≤ r && r < 256+d+2 then
    let y := snd c i
    let a := y%512
    let b := y/512%512
    if !full || a < 256 || b < 256 || a ≥ 511 || b ≥ 511 ||
        c[i]? != some (two w (0x18000000+a+512*b)) then return .reject
    return .scale (a+(r-(256+d))) (b+(r-(256+d)))
  if Raw.matrix w && 256+d ≤ r && r < 256+d+4 then return .matrix (256+d)
  return if preserved c i r then .copy r else .reject

-- For dQ the branch pair selects exactly one of two MMAC tails.
-- A reverse traversal out of the second taken arm remembers the
-- nonfinal iteration until the earlier branch has been checked.
def qMark (view : Bool) (i j : Nat) (flag : Bool) :=
  view && ((i == 1421 && j == 1537) || (i == 3311 && j == 3427) ||
    (flag && ((i == 1420 && j == 1421) || (i == 3310 && j == 3311))))

def qAllowed (view : Bool) (i j : Nat) (flag : Bool) :=
  !(view && flag && ((i == 1323 && j == 1420) || (i == 3213 && j == 3310)))

def Tag (j t : Nat) (flag : Bool) :=
  flag = true → ((j = 1420 ∨ j = 1421) → t+1 ≠ 2) ∧
    ((j = 3310 ∨ j = 3311) → t+1 ≠ 3)

inductive View where
  | ordinary
  | query
  | norm (skip join exit : Nat)
  deriving DecidableEq, Repr

-- While walking backwards, remember the SCC0 jump across the
-- normalizer until the earlier SCC1 branch has been inspected.
def mark (mode : View) (i j : Nat) (flag : Bool) :=
  match mode with
  | .ordinary => false
  | .query => qMark true i j flag
  | .norm _ b e => (i == b+1 && j == e) || (flag && i == b && j == b+1)

def allowed (mode : View) (i j : Nat) (flag : Bool) :=
  match mode with
  | .ordinary => true
  | .query => qAllowed true i j flag
  | .norm a b _ => !(flag && i == a && j == b)

def Feasible (a b e : Nat) (h : Hist) :=
  ∀ gap rest, h ≠ gap ++ e::(b+1)::b::a::rest

def Clear (a b j : Nat) (h : Hist) (flag : Bool) :=
  flag = true →
    (j = b → ∀ tail, h ≠ a::tail) ∧ (j = b+1 → ∀ tail, h ≠ b::a::tail)

def Path (g : Sync.Graph) (mode : View) (flag : Bool) (j : Nat) (h : Hist) :=
  Arrive g j h ∧ match mode with
  | .ordinary => True
  | .query => ∃ x w t, CausalK.Trace g .dq x w t j h ∧ Tag j t flag
  | .norm a b e => Feasible a b e (j::h) ∧ Clear a b j h flag

variable {c : Code} {g : Sync.Graph} {view : View} {flag : Bool} {i j : Nat} {x : Hist}

theorem fromCounter {u w t} (h : CausalK.Trace g .dq u w t j x) :
    Path g .query false j x := by
  refine ⟨?_,⟨u,w,t,h,by simp [Tag]⟩⟩
  induction h with
  | start => exact .start
  | next _ node edge _ _ ih => exact .next ih node edge

theorem paired {a t} (keep : CausalK.keep .dq a t i j = true)
    (h : Tag j (CausalK.tick .dq t i) flag) :
    qAllowed true i j flag = true ∧ Tag i t (qMark true i j flag) := by
  constructor
  · simp only [qAllowed,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    intro bad
    obtain ⟨⟨_,f⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := bad
    · have v := (h f).1 (Or.inl rfl)
      simp [CausalK.keep,CausalK.branch,CausalK.trips] at keep
      apply v; change t+1 = _; omega
    · have v := (h f).2 (Or.inl rfl)
      simp [CausalK.keep,CausalK.branch,CausalK.trips] at keep
      apply v; change t+1 = _; omega
  · intro m
    simp only [qMark,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at m
    rcases m.2 with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · simp [CausalK.keep,CausalK.branch,CausalK.trips] at keep
      exact ⟨by omega,by omega⟩
    · simp [CausalK.keep,CausalK.branch,CausalK.trips] at keep
      exact ⟨by omega,by omega⟩
    · exact ⟨fun _ => (h f).1 (Or.inr rfl),by omega⟩
    · exact ⟨by omega,fun _ => (h f).2 (Or.inr rfl)⟩

theorem previous (p : Path g view flag j (i::x)) :
    allowed view i j flag = true ∧ Path g view (mark view i j flag) i x := by
  obtain ⟨path,mode⟩ := p
  cases path with
  | next a _ _ =>
    cases view with
    | ordinary => exact ⟨rfl,a,True.intro⟩
    | query =>
      obtain ⟨u,w,t,tr,h⟩ := mode
      cases tr with
      | next before _ _ _ keep =>
        obtain ⟨ok,pr⟩ := paired keep h
        exact ⟨ok,a,⟨u,w,_,before,pr⟩⟩
    | norm u b e =>
      obtain ⟨exc,clear⟩ := mode
      refine ⟨?_,a,⟨?_,?_⟩⟩
      · simp only [allowed,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,beq_iff_eq]
        rintro ⟨⟨f,rfl⟩,rfl⟩
        exact (clear f).1 rfl x rfl
      · intro gap rest eq
        exact exc (j::gap) rest (congrArg (j :: ·) eq)
      · intro m
        simp only [mark,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at m
        rcases m with ⟨rfl,rfl⟩|⟨⟨f,rfl⟩,rfl⟩
        · exact ⟨by omega,fun _ rest eq => exc [] rest (by simp [eq])⟩
        · exact ⟨fun _ rest eq => (clear f).2 rfl rest (by simp [eq]),by omega⟩

theorem before (p : Path g view flag j x) {gap y} (eq : x = gap ++ i::y) :
    Path g view false i y := by
  subst x
  induction gap generalizing j flag with
  | nil =>
    obtain ⟨_,a,b⟩ := previous p
    refine ⟨a,?_⟩
    cases view with
    | ordinary => exact True.intro
    | query =>
      obtain ⟨u,w,t,tr,_⟩ := b
      exact ⟨u,w,t,tr,by simp [Tag]⟩
    | norm => exact ⟨b.1,by simp [Clear]⟩
  | cons k ks ih => exact ih (previous p).2

-- Proposal generation can only add work. Independently verify closure
-- of the result, absence of entry live-ins, all roots and all exits.
structure Key where
  pc : Nat
  reg : Nat
  recur : Bool
  alt : Bool
  deriving DecidableEq, Hashable, Repr, Inhabited

abbrev Pool := Std.HashSet Key

def roots (qs : List Chain) := qs.flatMap fun q =>
  match q.steps with
  | [] => []
  | s::_ => (List.range 4).map fun d => Key.mk s.pc (256+s.c+d) q.transposed false

def prevKey (view : View) (k : Key) (i r : Nat) :=
  Key.mk i r k.recur (mark view i k.pc k.alt)

def visit (c : Code) (l : Reconverge.Labels) (view : View) (p : Pred)
    (initial : List Key) : Pool := Id.run do
  let mut seen : Pool := {}
  let mut todo := initial
  for _ in [:initial.length+512*p.size] do
    let k::rest := todo | break
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k
    for i in pred p k.pc do
      if allowed view i k.pc k.alt then
        match decode c l i k.reg with
        | .copy r | .scale r _ => todo := prevKey view k i r :: todo
        | _ => pure ()
  return seen

def endsAt (qs : List Chain) (i base : Nat) :=
  qs.any fun q => q.transposed &&
    match q.steps with
    | [] => false
    | s::ss => let e := last s ss
               e.pc == i && 256+e.dst == base

def rule (c : Code) (l : Reconverge.Labels) (view : View) (qs : List Chain)
    (s : Pool) (k : Key) (i : Nat) :=
  !allowed view i k.pc k.alt ||
  match decode c l i k.reg with
  | .reject => false
  | .zero => true
  | .copy r => s.contains (prevKey view k i r)
  | .scale r _ => k.recur && s.contains (prevKey view k i r)
  | .matrix b => k.recur && b ≤ k.reg && k.reg < b+4 && endsAt qs i b

def check (c : Code) (l : Reconverge.Labels) (view : View) (qs : List Chain)
    (p : Pred) (s : Pool) :=
  (roots qs).all s.contains && s.toList.all fun k =>
    k.pc != 0 && (pred p k.pc).all (rule c l view qs s k)

def accepts (c : Code) (l : Reconverge.Labels) (view : View) (qs : List Chain) :=
  match Sync.graph c with
  | none => false
  | some g =>
    let p := parents g
    CausalSource.covers p g && check c l view qs p (visit c l view p (roots qs))

-- Histories and component numbers are kept in every event. The list
-- runs newest first, so evaluation recurses into the older prefix.
inductive Event where
  | scale (h : Hist) (factor : Nat) (left : Bool)
  | chunk (d : Nat) (ops : List Visit)

variable {qs : List Chain} {fs : List Flow} {bf : Bool} {l : Reconverge.Labels}

inductive Derives (c : Code) (bf : Bool) (g : Sync.Graph) (l : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) : Bool → Hist → Nat → List Event → Prop
  | zero {mode i x r} (p : Arrive g i x) (op : decode c l i r = .zero) :
      Derives c bf g l qs fs mode (i::x) r []
  | copy {mode i x r src es} (p : Arrive g i x) (op : decode c l i r = .copy src)
      (prev : Derives c bf g l qs fs mode x src es) :
      Derives c bf g l qs fs mode (i::x) r es
  | scale {i x r src f es} (p : Arrive g i x) (op : decode c l i r = .scale src f)
      (prev : Derives c bf g l qs fs true x src es) :
      Derives c bf g l qs fs true (i::x) r (.scale x f (fst c i/2^25 == 5)::es)
  | chunk {q s ss x y tail es d}
      (mem : q ∈ qs) (head : q.steps = s::ss) (range : d < 4)
      (trace : DynamicChain.Trace c bf g s ss x y tail)
      (packed : q.transposed = true → ∀ e ∈ ((s,y)::tail), Packed c bf g qs fs e)
      (prev : Derives c bf g l qs fs q.transposed y (256+s.c+d) es) :
      Derives c bf g l qs fs true ((last s ss).pc::x) (256+(last s ss).dst+d)
        (.chunk d ((s,y)::tail)::es)

theorem direct {r es} (h : Derives c bf g l qs fs false x r es) : es = [] := by
  generalize eq : false = b at h
  induction h with
  | zero => rfl
  | copy _ _ _ ih => exact ih eq
  | scale | chunk => contradiction

variable {α : Type}
abbrev Scalar (α : Type) := Hist → Nat → α

def get (v : Wave α) (a : Scalar α) (lane : Nat) (x : Hist) (r : Nat) :=
  if r < 256 then a x r else v lane x (r-256) 2

-- Only the local register transfer of a single move, multiply,
-- or preserved port is added to the existing instruction semantics.
def multiply (o : Ops α) (x f : α) (left : Bool) :=
  if left then o.mul f x else o.mul x f

structure Local (c : Code) (bf : Bool) (g : Sync.Graph) (l : Reconverge.Labels)
    (v : Wave α) (a : Scalar α) (o : Ops α) (mac : Mac α) (zero : α) : Prop where
  machine : Machine c bf g v o mac
  step : ∀ i x r lane, Arrive g i x → lane < 64 →
    let read := get v a lane
    match decode c l i r with
    | .zero => read (i::x) r = zero
    | .copy src => read (i::x) r = read x src
    | .scale src f => read (i::x) r = multiply o (read x src) (read x f) (fst c i/2^25 == 5)
    | _ => True

def value (v : Wave α) (a : Scalar α) (o : Ops α) (mac : Mac α)
    (zero : α) (lane : Nat) : List Event → α
  | [] => zero
  | .scale x factor left::es =>
    multiply o (value v a o mac zero lane es) (get v a lane x factor) left
  | .chunk d ops::es => ops.foldl (issueAt v mac lane d) (value v a o mac zero lane es)

theorem eval {mode r es} (h : Derives c bf g l qs fs mode x r es)
    {v : Wave α} {a : Scalar α} {o : Ops α} {mac : Mac α} {z : α}
    (sem : Local c bf g l v a o mac z) (lane : Nat) (hl : lane < 64) :
    get v a lane x r = value v a o mac z lane es := by
  induction h with
  | @zero _ _ _ r p op =>
    have st := sem.step _ _ r lane p hl
    simp only [op] at st
    exact st
  | @copy _ _ _ r _ _ p op _ ih =>
    have st := sem.step _ _ r lane p hl
    simp only [op] at st
    exact st.trans ih
  | @scale _ _ r _ _ _ p op _ ih =>
    have st := sem.step _ _ r lane p hl
    simp only [op] at st
    rw [st,ih]; rfl
  | chunk _ _ hd tr _ _ ih =>
    rw [value,← ih]
    simp only [get,Nat.add_assoc,Nat.not_lt.mpr (Nat.le_add_right _ _),
      ↓reduceIte,Nat.add_sub_cancel_left]
    exact tr.2.2.2 sem.machine lane _ hl hd

theorem startEarlier {s ss y tail}
    (h : DynamicChain.path g (s,y) (last s ss).pc x tail) :
    ∃ gap, (last s ss).pc::x = gap ++ s.pc::y := by
  suffices step : ∀ (e : Visit) (i : Nat) (zs : Hist) (ts : List Visit),
      DynamicChain.path g e i zs ts → ∃ gap, i::zs = gap ++ e.1.pc::e.2
    from step (s,y) _ _ tail h
  intro e i zs ts
  induction ts generalizing e with
  | nil =>
    intro h
    exact ⟨[],by rw [h.1,h.2]; rfl⟩
  | cons a ts ih =>
    intro h
    obtain ⟨gap,hgap⟩ := ih a h.2
    obtain ⟨more,moreEq⟩ := h.1.2
    exact ⟨gap ++ a.1.pc::more,by simp only [hgap,moreEq,List.append_assoc,List.cons_append]⟩

def Roots (qs : List Chain) (pool : Pool) :=
  ∀ q ∈ qs, ∀ s ss, q.steps = s::ss → ∀ d, d < 4 →
    Key.mk s.pc (256+s.c+d) q.transposed false ∈ pool

theorem rootProof {pool : Pool} (h : (roots qs).all pool.contains = true) :
    Roots qs pool := by
  intro q mem s ss eq d hd
  apply Std.HashSet.contains_iff_mem.mp
  apply List.all_eq_true.mp h
  apply List.mem_flatMap.mpr
  refine ⟨q,mem,?_⟩
  rw [eq]
  exact List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩

theorem priorChunk {base : Nat} (yes : endsAt qs i base = true) :
    ∃ q ∈ qs, q.transposed = true ∧ ∃ s ss, q.steps = s::ss ∧
      (last s ss).pc = i ∧ 256+(last s ss).dst = base := by
  obtain ⟨q,mem,h⟩ := List.any_eq_true.mp yes
  obtain ⟨tr,h⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨q,mem,tr,?_⟩
  cases e : q.steps with
  | nil => simp [e] at h
  | cons s ss => exact ⟨s,ss,rfl,by simpa [e] using h⟩

theorem expand {p pool}
    (dyn : DynamicChain.Whole c bf g qs fs)
    (edges : CausalSource.Covers p g) (ok : check c l view qs p pool = true) :
    ∀ (k : Key) (xs : Hist), Path g view k.alt k.pc xs → k ∈ pool →
      ∃ es, Derives c bf g l qs fs k.recur xs k.reg es := by
  have root := rootProof (Bool.and_eq_true _ _ |>.mp ok).1
  simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList,bne_iff_ne] at ok
  suffices depth : ∀ (n : Nat) (k : Key) (xs : Hist), xs.length < n →
      Path g view k.alt k.pc xs → k ∈ pool →
      ∃ es, Derives c bf g l qs fs k.recur xs k.reg es
    from fun k xs => depth (xs.length+1) k xs (by omega)
  intro n
  induction n with
  | zero => intro k xs small; omega
  | succ n ih =>
    intro k xs small path hk
    obtain ⟨notStart,valid⟩ := ok.2 k hk
    rcases k with ⟨j,r,t,f⟩
    cases xs with
    | nil => cases path.1; exact (notStart rfl).elim
    | cons i xs =>
      have size : xs.length < n := by simp at small; exact small
      obtain ⟨yes,here⟩ := previous path
      have edge : i ∈ pred p j := by
        cases path.1 with
        | next _ node e => exact edges _ _ _ node e
      have safe := valid _ edge
      simp only [rule,yes,Bool.not_true,Bool.false_or] at safe
      cases op : decode c l i r with
      | reject => simp [op] at safe
      | zero => exact ⟨[],.zero here.1 op⟩
      | copy src =>
        simp only [op,Std.HashSet.contains_iff_mem] at safe
        obtain ⟨es,old⟩ := ih _ xs size here safe
        exact ⟨es,.copy here.1 op old⟩
      | scale src factor =>
        simp only [op,Bool.and_eq_true,Std.HashSet.contains_iff_mem] at safe
        obtain ⟨rfl,hit⟩ := safe
        obtain ⟨es,old⟩ := ih _ xs size here hit
        exact ⟨_,.scale here.1 op old⟩
      | matrix base =>
        simp only [op,Bool.and_eq_true,decide_eq_true_eq] at safe
        obtain ⟨⟨⟨rfl,lo⟩,hi⟩,prior⟩ := safe
        obtain ⟨q,mem,_,s,ss,head,lastpc,dst⟩ := priorChunk prior
        subst i base
        let d := r-(256+(last s ss).dst)
        have dist : d < 4 := by unfold d; omega
        obtain ⟨y,tail,tr,packed⟩ := (dyn q mem s ss head).2 _ here.1
        obtain ⟨gap,gapEq⟩ := startEarlier tr.2.1
        have sy : y.length < n := by
          have len := congrArg List.length gapEq
          simp only [List.length_cons,List.length_append] at len
          omega
        have entry := before path (gap:=gap) gapEq
        obtain ⟨es,old⟩ := ih _ y sy entry (root q mem s ss head d dist)
        have result := Derives.chunk mem head dist tr packed old
        rw [show 256+(last s ss).dst+d = r by unfold d; omega] at result
        exact ⟨_,result⟩

-- A constant other than zero must NOT pass as the origin of a sum.
-- Replace the inline zero with one at each demanded reset, preserving
-- the destination, instruction form and the predecessor edge.
def challenges (c : Code) (l : Reconverge.Labels) (view : View) (p : Pred)
    (s : Pool) : List (Key × Nat) :=
  s.toList.flatMap fun k =>
    ((pred p k.pc).filter fun i => allowed view i k.pc k.alt &&
      decode c l i k.reg == .zero).map fun i => (k,i)

def rejects (c : Code) (l : Reconverge.Labels) (view : View) (qs : List Chain) :=
  match Sync.graph c with
  | none => false
  | some g =>
    let p := parents g
    let pool := visit c l view p (roots qs)
    let edits := challenges c l view p pool
    !edits.isEmpty && edits.all fun (k,i) =>
      fst c i % 256 == 128 && !rule (c.set! i (fst c i + 1)) l view qs pool k i

-- Produces one expression per accumulator component. All 64 lanes and
-- every interpretation of the arithmetic share that same expression.
def Whole (c : Code) (bf : Bool) (g : Sync.Graph) (l : Reconverge.Labels)
    (view : View) (qs : List Chain) (fs : List Flow) :=
  ∀ q ∈ qs, ∀ s ss, q.steps = s::ss →
    ∀ x, Path g view false (last s ss).pc x →
    ∃ y tail, DynamicChain.Trace c bf g s ss x y tail ∧
      (q.transposed = true → ∀ e ∈ ((s,y)::tail), Packed c bf g qs fs e) ∧
      ∀ d, d < 4 → ∃ es,
        Derives c bf g l qs fs q.transposed y (256+s.c+d) es ∧
        (q.transposed = false → es = []) ∧
        ∀ {α : Type} {v : Wave α} {a : Scalar α} {o : Ops α} {mac : Mac α} {z : α},
          Local c bf g l v a o mac z → ∀ lane, lane < 64 →
          v lane ((last s ss).pc::x) ((last s ss).dst+d) 2 =
            value v a o mac z lane (.chunk d ((s,y)::tail)::es)

def Certified (c : Code) (bf : Bool) (l : Reconverge.Labels)
    (view : View) (qs : List Chain) (fs : List Flow) :=
  ∃ g, Sync.graph c = some g ∧
    (∀ i, Reconverge.label l i = .full → Needs g i c) ∧ Whole c bf g l view qs fs

theorem certify (ok : accepts c l view qs = true)
    (exec : Reconverge.accepts c l = true) (dynamic : DynamicChain.Certified c bf qs fs) :
    Certified c bf l view qs fs := by
  obtain ⟨g,hg,dyn⟩ := dynamic
  simp only [accepts,hg,Bool.and_eq_true] at ok
  simp only [Reconverge.accepts,hg] at exec
  refine ⟨g,hg,?_,?_⟩
  · intro i h state arrived
    have inv := Reconverge.invariant exec arrived
    rw [h] at inv
    exact inv
  intro q mem s ss eq x path
  obtain ⟨y,tail,tr,packed⟩ := (dyn q mem s ss eq).2 _ path.1
  refine ⟨y,tail,tr,packed,?_⟩
  intro d hd
  obtain ⟨gap,link⟩ := startEarlier tr.2.1
  have start : Path g view false s.pc y := by
    cases gap with
    | nil =>
      obtain ⟨a,b⟩ := List.cons.inj link
      rw [← a,← b]
      exact path
    | cons i more =>
      have b := (List.cons.inj link).2
      exact before path b
  have root := rootProof (Bool.and_eq_true _ _ |>.mp ok.2).1 q mem s ss eq d hd
  obtain ⟨es,prev⟩ := expand dyn (covered ok.1) ok.2 _ _ start root
  refine ⟨es,prev,fun h => direct (h ▸ prev),?_⟩
  intro β v a o mac z sem lane hl
  have final := eval (Derives.chunk mem eq hd tr packed prev) sem lane hl
  simpa only [get,Nat.add_assoc,Nat.not_lt.mpr (Nat.le_add_right _ _),
    ↓reduceIte,Nat.add_sub_cancel_left] using final

#print axioms fromCounter
#print axioms paired
#print axioms expand
#print axioms eval
#print axioms certify

end Hcu.Attention.Accumulator
