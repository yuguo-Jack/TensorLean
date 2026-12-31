import Hcu.Check.Gain
import Hcu.Check.Direct

namespace Hcu.Attention.LogitPath
open Raw CausalSource WidePack CausalFlow
open DeltaUse (Slot)

-- Inputs of the two pointwise operations are indexed by the dP
-- destination, independently of the score operands of the FMA.
def anchor (q : Bool) (s : Slot) :=
  (if q then 912+1890*s.alt.toNat else 1179+1902*s.alt.toNat) + s.group

def port (c : Code) (q : Bool) (s : Slot) := fst c (anchor q s)%256 + s.comp
def same (c : Code) (q : Bool) (fs : List Flow) (f : Flow) (s : Slot) :=
  if q then DeltaUse.same c true s f else KBias.associated c fs f s

inductive Op where
  | copy (src : Nat)
  | select (bits no yes : Nat)
  | mask
  | reject
  deriving Repr, Inhabited

-- Scalar registers 0..103, vector registers 256..511.
-- Classify only the precise encodings. No priority heuristic is
-- allowed to decide which arm of a conditional move was taken.
def decode (c : Code) (l : Reconverge.Labels) (i r : Nat) : Op := Id.run do
  let w := fst c i
  if r < 104 && c[i]? == some (two (0xbe8000ff+65536*r) QBias.negInf) then return .mask
  if 256 ≤ r && r < 512 && decide (Reconverge.label l i = .full) then
    let d := r-256
    let a := w%512
    if c[i]? == some (two (0x7e0002ff+131072*d) QBias.negInf) then return .mask
    if (a < 104 || 256 ≤ a) && c[i]? == some (0x7e000200+131072*d+a) then return .copy a
    let b := w/512%256
    if 256 ≤ a && c[i]? == some (131072*d+512*b+a) then return .select 106 a (256+b)
    let y := snd c i
    let x := y%512
    let z := y/512%512
    let cc := y/262144
    if 256 ≤ x && 256 ≤ z && cc < 104 && cc%2 == 0 &&
        c[i]? == some (two (0xd1000000+d) y) then return .select cc x z
  if Gain.stable c i r then return .copy r
  return .reject

abbrev Key := Nat × Nat
abbrev Pool := Std.HashSet Key

def visit (c : Code) (l : Reconverge.Labels) (p : Pred) (a r : Nat) (root : Key) : Pool := Id.run do
  let mut seen : Pool := {}
  let mut todo := [root]
  for _ in [:512*p.size+1] do
    let k::rest := todo | break
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k
    for i in pred p k.1 do
      if i == a && k.2 == 256+r then continue
      match decode c l i k.2 with
      | .copy r => todo := (i,r)::todo
      | .select _ x y => todo := (i,x)::(i,y)::todo
      | _ => pure ()
  return seen

def valid (c : Code) (l : Reconverge.Labels) (a r : Nat) (seen : Pool) (k : Key) (i : Nat) :=
  if i == a && k.2 == 256+r then true else
  match decode c l i k.2 with
  | .mask => true
  | .reject => false
  | .copy u => seen.contains (i,u)
  | .select _ x y => seen.contains (i,x) && seen.contains (i,y)

def root (f : Flow) : Key := (f.affine,256+f.score)
def closed (c : Code) (l : Reconverge.Labels) (p : Pred) (a r : Nat) (f : Flow) :=
  let seen := visit c l p a r (root f)
  seen.contains (root f) && seen.toList.all fun k =>
    k.1 != 0 && (pred p k.1).all (valid c l a r seen k)

def terminal (c : Code) (l : Reconverge.Labels) (a r : Nat) :=
  match decode c l a (256+r) with
  | .reject => true
  | _ => false

def accepts (c : Code) (l : Reconverge.Labels) (q : Bool) (qs : List Chain) (fs : List Flow) :=
  (Sync.graph c).any fun g =>
    let p := parents g
    CausalSource.covers p g && fs.all fun f =>
      (DeltaUse.slots q).any fun s =>
        same c q fs f s && terminal c l (anchor q s) (port c q s) && qs.any (Direct.identifies (anchor q s) (port c q s)) &&
          closed c l p (anchor q s) (port c q s) f

-- Track the actual predicate, including the scalar mask pair used by
-- e64. A masked lane retains a literal origin rather than a real zero.
abbrev Flags := Hist → Nat → Bool
inductive Result where
  | matrix (before : Hist)
  | masked (pc : Nat) (before : Hist) (reg : Nat)

inductive Follows (c : Code) (l : Reconverge.Labels) (flag : Flags) (a r : Nat) :
    Hist → Nat → Result → Prop
  | product {y} : Follows c l flag a r (a::y) (256+r) (.matrix y)
  | masked {i y k} (step : decode c l i k = .mask) :
      Follows c l flag a r (i::y) k (.masked i y k)
  | copy {i y k src out} (step : decode c l i k = .copy src)
      (older : Follows c l flag a r y src out) : Follows c l flag a r (i::y) k out
  | select {i y k cc lo hi out} (step : decode c l i k = .select cc lo hi)
      (older : Follows c l flag a r y (if flag y cc then hi else lo) out) :
      Follows c l flag a r (i::y) k out

variable {c : Code} {l : Reconverge.Labels} {g : Sync.Graph} {a r k i : Nat}
    {xs : Hist} {flag : Flags} {out : Result} {p : Pred} {f : Flow}

theorem follows (cover : Covers p g) (ok : closed c l p a r f = true)
    (path : Arrive g f.affine xs) (flag : Flags) :
    ∃ out, Follows c l flag a r xs (256+f.score) out := by
  let seen := visit c l p a r (root f)
  change (seen.contains (root f) && seen.toList.all fun k =>
    k.1 != 0 && (pred p k.1).all (valid c l a r seen k)) = true at ok
  simp only [Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList,
    Std.HashSet.contains_iff_mem,bne_iff_ne] at ok
  suffices aux : ∀ i y, Arrive g i y → ∀ u, (i,u) ∈ seen →
      ∃ out, Follows c l flag a r y u out from aux _ _ path _ ok.1
  intro i y tr
  induction tr with
  | start =>
    intro u mem
    exact False.elim ((ok.2 _ mem).1 rfl)
  | @next j t n z prior node edge ih =>
    intro u mem
    have step := (ok.2 _ mem).2 j (cover j t n node edge)
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at step
    split at step
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,.product⟩
    next =>
      cases action : decode c l j u with
      | reject => simp [action] at step
      | mask => exact ⟨_,.masked action⟩
      | copy t =>
        simp only [action,Std.HashSet.contains_iff_mem] at step
        obtain ⟨o,link⟩ := ih t step
        exact ⟨o,.copy action link⟩
      | select cc x y =>
        simp only [action,Bool.and_eq_true,Std.HashSet.contains_iff_mem] at step
        obtain ⟨o,link⟩ := ih (if flag z cc then y else x) (by split; exact step.2; exact step.1)
        exact ⟨o,.select action link⟩

def site (a : Nat) : Result → Hist
  | .masked j y _ => j::y
  | .matrix y => a::y

theorem suffixAt (link : Follows c l flag a r xs k out) : site a out <:+ xs := by
  induction link with
  | product | masked => exact List.suffix_refl _
  | copy _ _ ih | select _ _ ih => exact ih.trans (List.suffix_cons _ _)

variable {α : Type}
abbrev File (α : Type) := Hist → Nat → α

def Machine (c : Code) (g : Sync.Graph) (l : Reconverge.Labels)
    (flag : Flags) (read : File α) (neg : α) :=
  ∀ i y k, Arrive g i y →
    match decode c l i k with
    | .reject => True
    | .mask => read (i::y) k = neg
    | .copy s => read (i::y) k = read y s
    | .select cc x z => read (i::y) k = read y (if flag y cc then z else x)

def value (a r : Nat) (read : File α) (neg : α) : Result → α
  | .matrix y => read (a::y) (256+r)
  | .masked .. => neg

theorem eval {read : File α} {neg : α} (link : Follows c l flag a r xs k out)
    (mach : Machine c g l flag read neg) (path : Arrive g i xs) :
    read xs k = value a r read neg out := by
  induction link generalizing i with
  | product => rfl
  | @masked j y u step =>
    cases path with
    | next prior _ _ =>
      have eq := mach _ _ u prior
      rw [step] at eq
      exact eq
  | @copy j y u src out step _ ih =>
    cases path with
    | next prior _ _ =>
      have eq := mach _ _ u prior
      rw [step] at eq
      exact Eq.trans eq (ih prior)
  | @select j y u cc x z out step _ ih =>
    cases path with
    | next prior _ _ =>
      have eq := mach _ _ u prior
      rw [step] at eq
      exact Eq.trans eq (ih prior)

theorem maskOrigin {j y u}
    (link : Follows c l flag a r xs k (.masked j y u)) : decode c l j u = .mask := by
  generalize eq : Result.masked j y u = b at link
  induction link with
  | product => contradiction
  | masked step => cases eq; exact step
  | copy _ _ ih | select _ _ ih => exact ih eq


-- Replay a recorded path without evaluating a second, unrelated CFG.
-- The same history and predicate file determine at most one origin.
def replay (c : Code) (l : Reconverge.Labels) (flag : Flags) (a r : Nat) :
    Hist → Nat → Option Result
  | [], _ => none
  | i::y, k =>
    if i == a && k == 256+r then some (.matrix y) else
    match decode c l i k with
    | .mask => some (.masked i y k)
    | .copy s => replay c l flag a r y s
    | .select cc x z => replay c l flag a r y (if flag y cc then z else x)
    | .reject => none

theorem replayed (write : decode c l a (256+r) = .reject)
    (link : Follows c l flag a r xs k out) : replay c l flag a r xs k = some out := by
  induction link with
  | product => simp [replay]
  | @masked j y u step =>
    rw [replay]
    split
    next eq =>
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [eq.1,eq.2,write] at step
      contradiction
    next => simp only [step]
  | @copy j y u src o step older ih =>
    rw [replay]
    split
    next eq =>
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [eq.1,eq.2,write] at step
      contradiction
    next => exact (by simpa only [step] using ih)
  | @select j y u cc x z o step older ih =>
    rw [replay]
    split
    next eq =>
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [eq.1,eq.2,write] at step
      contradiction
    next => exact (by simpa only [step] using ih)

variable {q : Bool} {qs : List Chain} {fs : List Flow} {view : Accumulator.View}
open DynamicChain (Wave Mac Visit stream issueAt)

def file (v : Wave α) (sg : Accumulator.Scalar α) (lane : Nat) : File α :=
  Accumulator.get v sg lane

theorem vector (v : Wave α) (sg : Accumulator.Scalar α) (lane : Nat) :
    file v sg lane xs (256+r) = v lane xs r 2 := by
  simp [file,Accumulator.get,show ¬256+r < 256 by omega]

def Outcome (c : Code) (l : Reconverge.Labels) (g : Sync.Graph) (f : Flow)
    (xs : Hist) (flag : Flags) (a r : Nat) : Result → Prop
  | .masked i _ k => decode c l i k = .mask ∧
    ∀ {α : Type} {v : Wave α} {sg lane neg}, Machine c g l flag (file v sg lane) neg →
      v lane xs f.score 2 = neg
  | .matrix y =>
    ∃ es : List Visit, ∃ d, es.length = 8 ∧ d < 4 ∧
    (∀ e ∈ es, Arrive g e.1.pc e.2) ∧
    ∀ {α : Type} {v : Wave α} {sg lane neg op mac z},
      Accumulator.Local c true g l v sg op mac z →
      Machine c g l flag (file v sg lane) neg → lane < 64 →
      (stream v lane d es).length = 128 ∧
      v lane xs f.score 2 = v lane (a::y) r 2 ∧
      v lane xs f.score 2 = es.foldl (issueAt v mac lane d) z

def Checked (c : Code) (l : Reconverge.Labels) (q : Bool) (view : Accumulator.View)
    (qs : List Chain) (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, ∃ s ∈ DeltaUse.slots q, same c q fs f s = true ∧
    let a := anchor q s
    let r := port c q s
    Direct.Source c g l qs fs view a r ∧
    ∀ xs, Accumulator.Path g view false f.affine xs →
    ∀ flag, ∃ out, Follows c l flag a r xs (256+f.score) out ∧
      replay c l flag a r xs (256+f.score) = some out ∧ site a out <:+ xs ∧ Outcome c l g f xs flag a r out

theorem classify (src : Direct.Source c g l qs fs view a r)
    (tr : Accumulator.Path g view false f.affine xs)
    (link : Follows c l flag a r xs (256+f.score) out) :
    Outcome c l g f xs flag a r out := by
  cases out with
  | masked j y u =>
    refine ⟨maskOrigin link,?_⟩
    intro α v sg lane neg mach
    rw [← vector v sg]
    exact eval link mach tr.1
  | matrix y =>
    have suffix := suffixAt link
    obtain ⟨gap,eq⟩ := suffix
    have p : Accumulator.Path g view false a y := Accumulator.before tr (gap:=gap) eq.symm
    obtain ⟨ch,_,s,ss,d,_,_,len,hd,_,_,run⟩ := src
    obtain ⟨start,tail,trace,_,apply⟩ := run _ p
    have sz : tail.length = 7 := by simpa [← trace.1] using len
    refine ⟨(s,start)::tail,d,by rw [List.length_cons,sz],hd,trace.2.2.1,?_⟩
    intro α v sg lane neg op mac z localOps mach valid
    have values : v lane xs f.score 2 = v lane (a::y) r 2 := by
      rw [← vector v sg,← vector v sg]
      exact eval link mach tr.1
    obtain ⟨size,macs⟩ := apply localOps lane valid
    exact ⟨size,values,values.trans macs⟩

theorem certify (acc : Accumulator.Certified c true l view qs fs)
    (test : accepts c l q qs fs = true) : Checked c l q view qs fs := by
  obtain ⟨g,hg,_,whole⟩ := acc
  intro t ht f mem
  rw [hg] at ht
  cases ht
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true] at test
  obtain ⟨s,hs,pass⟩ := List.any_eq_true.mp (test.2 _ mem)
  simp only [Bool.and_eq_true] at pass
  have src := Direct.resolve whole pass.1.2
  have stop : decode c l (anchor q s) (256+port c q s) = .reject := by
    have ck := pass.1.1.2
    unfold terminal at ck
    split at ck <;> simp_all only [Bool.false_eq_true]
  refine ⟨s,hs,pass.1.1.1,src,?_⟩
  intro x path flag
  obtain ⟨out,h⟩ := follows (covered test.1) pass.2 path.1 flag
  exact ⟨out,h,replayed stop h,suffixAt h,classify src path h⟩

#print axioms certify

-- Give the checker a program whose dP and score still meet at
-- exactly the same FMA and packed MMAC consumers, but select adjacent
-- QK components. Both data paths of the conditional must be checked.
def lower (q : Bool) := if q then 1035 else 1346
def firstReg (q : Bool) := if q then 169 else 179
def movePC (q : Bool) := if q then 942 else 1266
def moveWord (q : Bool) := if q then 0x7e1e03a9 else 0x7f660383
def variant (c : Code) (q : Bool) := c.setIfInBounds (movePC q) (moveWord q+1)

def first : Slot := ⟨false,0,0⟩
def checkCopy (c : Code) (l : Reconverge.Labels) (i reg : Nat) :=
  match decode c l i reg with
  | .copy src => src == reg
  | _ => false

def splitArms (c : Code) (l : Reconverge.Labels) (p : Pred) (f : Flow) (a r : Nat) :=
  let reg := 256+f.score
  (pred p f.affine).all (· == 1034) &&
  (pred p 1034).all (fun i => i == 928 || i == 1033) &&
  [928,1033,1034].all (fun i => checkCopy c l i reg) &&
  closed c l p a r {f with affine := 928} &&
  closed c l p a (r+1) {f with affine := 1033}

def redirect (c : Code) (l : Reconverge.Labels) (q : Bool) (qs : List Chain) (fs : List Flow) :=
  let m := variant c q
  let a := anchor q first
  let r := port c q first
  c[movePC q]? == some (moveWord q) && Sync.graph m == Sync.graph c &&
    Reconverge.accepts m l && CausalFlow.accepts m qs fs l &&
    qs.any (Direct.identifies a (r+1)) &&
    (Sync.graph c).any fun g =>
      let p := parents g
      fs.any fun f => f.affine == lower q && f.score == firstReg q &&
        same c q fs f first && closed c l p a r f &&
        !closed m l p a r f &&
        if q then splitArms m l p f a r else closed m l p a (r+1) f

def shifted (q : Bool) (xs : Hist) := !q || xs[1]? == some 1033

theorem copied (hc : checkCopy c l i r = true) : decode c l i r = .copy r := by
  unfold checkCopy at hc
  cases eq : decode c l i r <;> simp [eq] at hc
  rw [hc]

theorem splitPath (cover : Covers p g) (pc : f.affine = 1035)
    (ok : splitArms c l p f a r = true) (path : Arrive g f.affine xs) (flag : Flags) :
    ∃ out, Follows c l flag a (if shifted true xs then r+1 else r) xs (256+f.score) out := by
  simp only [splitArms,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨one,two⟩,move⟩,skip⟩,take⟩ := ok
  rw [pc] at path one
  cases path with
  | @next i _ n y prev node edge =>
    have hi := one _ (cover _ _ _ node edge)
    subst i
    cases prev with
    | @next j _ u z earlier nd ed =>
      rcases two j (cover _ _ _ nd ed) with rfl|rfl
      · obtain ⟨out,h⟩ := follows cover skip earlier flag
        change ∃ t, Follows c l flag a r (1034::928::z) (256+f.score) t
        exact ⟨out,.copy (copied (move _ (by simp))) (.copy (copied (move _ (by simp))) h)⟩
      · obtain ⟨out,h⟩ := follows cover take earlier flag
        change ∃ t, Follows c l flag a (r+1) (1034::1033::z) (256+f.score) t
        exact ⟨out,.copy (copied (move _ (by simp))) (.copy (copied (move _ (by simp))) h)⟩

def Saved (c : Code) (l : Reconverge.Labels) (g : Sync.Graph) (f : Flow) (xs : Hist) (a r : Nat) :=
  ∀ flag, ∃ out, Follows c l flag a r xs (256+f.score) out ∧ site a out <:+ xs ∧
    (∀ i y k, out = .masked i y k → decode c l i k = .mask) ∧
    ∀ {α : Type} {read : File α} {neg}, Machine c g l flag read neg →
      read xs (256+f.score) = value a r read neg out

theorem saved (tr : Arrive g f.affine xs) (link : ∀ flag, ∃ out, Follows c l flag a r xs (256+f.score) out) :
    Saved c l g f xs a r := by
  intro flag
  obtain ⟨out,h⟩ := link flag
  refine ⟨out,h,suffixAt h,?_,fun m => eval h m tr⟩
  intro i y k eq
  subst out
  exact maskOrigin h

def Fault (c : Code) (l : Reconverge.Labels) (q : Bool) (qs : List Chain) (fs : List Flow) :=
  let m := variant c q
  let a := anchor q first
  let r := port c q first
  Sync.graph m = Sync.graph c ∧ CausalFlow.Certified m qs fs ∧
    ∀ g, Sync.graph c = some g →
    ∃ f ∈ fs, f.affine = lower q ∧ f.score = firstReg q ∧ same c q fs f first = true ∧
      qs.any (Direct.identifies a (r+1)) = true ∧
      ∀ x, Arrive g f.affine x →
        Saved c l g f x a r ∧ Saved m l g f x a (if shifted q x then r+1 else r)

theorem fault (check : accepts c l q qs fs = true)
    (test : redirect c l q qs fs = true) : Fault c l q qs fs := by
  simp only [redirect,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨⟨_,graph⟩,exec⟩,flow⟩,id⟩,hit⟩ := test
  refine ⟨graph,CausalFlow.certify flow exec,?_⟩
  intro g hg
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true] at check
  have cover := covered check.1
  simp only [hg,Option.any_some,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨f,hf,⟨⟨⟨⟨⟨pc,reg⟩,same⟩,old⟩,_⟩,new⟩⟩ := hit
  refine ⟨f,hf,pc,reg,same,id,?_⟩
  intro x tr
  refine ⟨saved tr (follows cover old tr),saved tr ?_⟩
  cases q with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at new
    exact follows cover new tr
  | true =>
    simp only [↓reduceIte] at new
    exact splitPath cover pc new tr

#print axioms fault

end Hcu.Attention.LogitPath
