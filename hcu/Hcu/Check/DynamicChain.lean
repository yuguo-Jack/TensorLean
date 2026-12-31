import Hcu.Check.CausalFlow

namespace Hcu.Attention.DynamicChain
open Raw CausalSource CausalFlow WidePack

abbrev Wave (α : Type) := Nat → State α
abbrev Mac (α : Type) := α → List (α × α) → α
abbrev Visit := Step × Hist

variable {α : Type}

-- The 16 operand pairs in issue order, before any rounding. A Mac
-- receives the entire instruction, including C, and is free to model
-- grouping and rounding within that instruction.
def pairs (v : Wave α) (x : Hist) (a b lane d : Nat) :=
  (List.range 16).map fun t =>
    (v (lane%16 + 16*(t/4)) x (a + t%4/2) (t%2),
     v (4*d + lane/16 + 16*(t/4)) x (b + t%4/2) (t%2))

def issueAt (v : Wave α) (mac : Mac α) (lane d : Nat) (acc : α) (e : Visit) :=
  mac acc (pairs v e.2 e.1.a e.1.b lane d)

def word (c : Code) (bf : Bool) (pc dst a b z : Nat) :=
  dst+4 ≤ 256 && z+4 ≤ 256 && a+2 ≤ 256 && b+2 ≤ 256 &&
  c[pc]? == some (two ((if bf then 0xffd40000 else 0xffd00000)+dst) (triplet a b z))

-- A local hardware obligation for a single instruction. The actual C
-- source is a register, never the previous projected accumulator.
structure Machine (c : Code) (bf : Bool) (g : Sync.Graph) (v : Wave α)
    (o : Ops α) (mac : Mac α) : Prop where
  alu : ∀ lane, lane < 64 → Sem c g o (v lane)
  mmac : ∀ pc x dst a b z lane d, Arrive g pc x → Needs g pc c →
    word c bf pc dst a b z = true → lane < 64 → d < 4 →
    v lane (pc::x) (dst+d) 2 = mac (v lane x (z+d) 2) (pairs v x a b lane d)

def last (s : Step) : List Step → Step
  | [] => s
  | t::ts => last t ts

def checked (c : Code) (bf : Bool) (l : Reconverge.Labels) (s : Step) : List Step → Bool
  | [] => word c bf s.pc s.dst s.a s.b s.c && decide (Reconverge.label l s.pc = .full)
  | t::ts => word c bf s.pc s.dst s.a s.b s.c && decide (Reconverge.label l s.pc = .full)
      && s.dst == t.c && checked c bf l t ts

def accepts (c : Code) (bf : Bool) (l : Reconverge.Labels) (qs : List Chain) :=
  qs.all fun q => match q.steps with
    | [] => false
    | s::ss => q.seed == s.c && checked c bf l s ss

def path (g : Sync.Graph) (prev : Visit) (endPC : Nat) (finish : Hist) : List Visit → Prop
  | [] => prev.1.pc = endPC ∧ prev.2 = finish
  | e::es => Prior g e.2 prev.1.pc prev.2 ∧ path g e endPC finish es

variable {c : Code} {g : Sync.Graph} {v : Wave α} {o : Ops α} {bf : Bool} {mac : Mac α}

-- Transport all 64 x 4 results along the very same history. No
-- independent choice of a witness for each lane or accumulator slot.
theorem tuple {i j r x} (arr : Arrive g j x)
    (src : Reaches g c (fixed j r 4 i)) :
    ∃ y, Prior g x i y ∧ ∀ {α : Type} {bf : Bool} {v : Wave α} {o : Ops α} {mac : Mac α},
      Machine c bf g v o mac → ∀ lane d, lane < 64 → d < 4 →
      v lane x (r+d) 2 = v lane (i::y) (r+d) 2 := by
  obtain ⟨pc,gap,y,srcPC,fullPC,eq,ok⟩ := src x arr
  change (pc == i) = true at srcPC
  obtain rfl := beq_iff_eq.mp srcPC
  refine ⟨y,⟨earlier arr eq,gap,eq⟩,?_⟩
  clear src fullPC
  change ∀ k ∈ gap, ∀ d, d < 4 → preserved c k (256+r+d) = true at ok
  subst x
  intro β bf v o mac m lane d hl hd
  induction gap generalizing j with
  | nil => rfl
  | cons u a ih =>
    have prev : Arrive g u (a ++ pc::y) := earlier arr (a:=[]) rfl
    rw [List.cons_append,(m.alu lane hl).frame u _ _ _ prev (by
      rw [← Nat.add_assoc]; exact ok u (by simp) d hd)]
    exact ih (fun k h => ok k (List.mem_cons_of_mem _ h)) prev

def Trace (c : Code) (bf : Bool) (g : Sync.Graph)
    (s : Step) (ss : List Step) (x y : Hist) (tail : List Visit) :=
  tail.map Prod.fst = ss ∧ path g (s,y) (last s ss).pc x tail ∧
  (∀ e ∈ ((s,y)::tail), Arrive g e.1.pc e.2) ∧
  ∀ {α : Type} {v : Wave α} {o : Ops α} {mac : Mac α}, Machine c bf g v o mac →
    ∀ lane d, lane < 64 → d < 4 →
    v lane ((last s ss).pc::x) ((last s ss).dst+d) 2 =
    ((s,y)::tail).foldl (issueAt v mac lane d) (v lane y (s.c+d) 2)

theorem replay {l mode tr}
    (exec : ∀ i, Reconverge.label l i = .full → Needs g i c)
    {s : Step} {ss : List Step} {x prev}
    (ok : checked c bf l s ss = true)
    (edges : ∀ d ∈ requests mode c tr prev (s::ss), Reaches g c d)
    (arr : Arrive g (last s ss).pc x) :
    ∃ y tail, Trace c bf g s ss x y tail := by
  induction ss generalizing prev s with
  | nil =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨x,[],rfl,⟨rfl,rfl⟩,?_,?_⟩
    · simp only [List.mem_singleton]; rintro _ rfl; exact arr
    · intro β v o mac m lane d hl hd
      exact m.mmac _ _ _ _ _ _ lane d arr (exec _ ok.2) ok.1 hl hd
  | cons t ts ih =>
    simp only [checked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨encode,full⟩,same⟩,rest⟩ := ok
    have further : ∀ d ∈ requests mode c tr (some s) (t::ts), Reaches g c d :=
      fun d hd => edges d (List.mem_append_right _ hd)
    obtain ⟨u,tail,map,ord,vis,eval⟩ := ih rest further arr
    have here := vis (t,u) (by simp)
    have link := further (fixed t.pc t.c 4 s.pc) (by simp [requests,inputs])
    obtain ⟨y,prior,copy⟩ := tuple here link
    refine ⟨y,(t,u)::tail,by simp [map],⟨prior,ord⟩,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with eq|mem
      · subst e; exact prior.1
      · exact vis e mem
    · intro β v o mac m lane d hl hd
      rw [last,eval m lane d hl hd,List.foldl_cons,copy m lane d hl hd,← same,
        m.mmac _ _ _ _ _ _ lane d prior.1 (exec _ full) encode hl hd]
      rfl

def Packed (c : Code) (bf : Bool) (g : Sync.Graph) (qs : List Chain)
    (fs : List Flow) (e : Visit) :=
  ∀ t ∈ uses e.1, ∀ half ∈ [0,1], ∃ f ∈ fs,
    f.pack = t.1 ∧ f.dst = t.2 ∧ f.half = half ∧ encoded c qs f = true ∧
    ∀ (α : Type) (v : Wave α) (o : Ops α) (mac : Mac α), Machine c bf g v o mac →
      ∀ lane, lane < 64 → Result o (v lane) g f e.2

def Whole (c : Code) (bf : Bool) (g : Sync.Graph) (qs : List Chain) (fs : List Flow) :=
  ∀ q ∈ qs, ∀ s ss, q.steps = s::ss → q.seed = s.c ∧
  ∀ x, Arrive g (last s ss).pc x →
    ∃ y tail, Trace c bf g s ss x y tail ∧
      (q.transposed = true → ∀ e ∈ ((s,y)::tail), Packed c bf g qs fs e)

def Certified (c : Code) (bf : Bool) (qs : List Chain) (fs : List Flow) :=
  ∃ g, Sync.graph c = some g ∧ Whole c bf g qs fs

theorem certify {mode qs fs l} (ok : accepts c bf l qs = true)
    (src : CausalSource.Certified mode bf c qs)
    (flow : CausalFlow.Certified c qs fs)
    (exec : Reconverge.accepts c l = true) : Certified c bf qs fs := by
  obtain ⟨g,hg,_,_,every,_⟩ := src
  obtain ⟨g',hg',delivered⟩ := flow
  rw [hg] at hg'
  obtain rfl := Option.some.inj hg'
  simp only [Reconverge.accepts,hg] at exec
  have masks : ∀ i, Reconverge.label l i = .full → Needs g i c := by
    intro i h state arrived
    have inv := Reconverge.invariant exec arrived
    rw [h] at inv
    exact inv
  refine ⟨g,hg,?_⟩
  intro q hq s ss eq
  have shape := List.all_eq_true.mp ok q hq
  simp only [eq,Bool.and_eq_true,beq_iff_eq] at shape
  refine ⟨shape.1,?_⟩
  intro x arr
  have edges : ∀ d ∈ requests mode c q.transposed none (s::ss), Reaches g c d := by
    intro d hd
    exact every d (List.mem_flatMap.mpr ⟨q,hq,by rw [eq]; exact hd⟩)
  obtain ⟨y,tail,tr⟩ := replay masks shape.2 edges arr
  refine ⟨y,tail,tr,?_⟩
  intro trans e he pair hp h hh
  have step : e.1 ∈ q.steps := by
    rw [eq,← tr.1]
    exact List.mem_map_of_mem (f:=Prod.fst) he
  obtain ⟨f,hf,pc,r,half,enc,d⟩ := delivered q hq trans e.1 step pair hp h hh
  exact ⟨f,hf,pc,r,half,enc,fun _ v o _ m lane hl =>
    d _ o (v lane) (m.alu lane hl) e.2 (tr.2.2.1 e he)⟩


-- Mutate both instruction AND operand annotation. The modified words
-- still encode MMAC. Only the incoming-C link must fail at this pair.
def testLink (c : Code) (bf : Bool) (l : Reconverge.Labels) (a b : Step) :=
  let bad := {b with c := if b.c == 0 then 4 else 0}
  let op := (if bf then 0xffd40000 else 0xffd00000) + b.dst
  let changed := c.set! b.pc (two op (triplet b.a b.b bad.c))
  checked changed bf l a [] && checked changed bf l bad [] && !checked changed bf l a [bad]

def rejects (c : Code) (bf : Bool) (l : Reconverge.Labels) (qs : List Chain) :=
  qs.all fun q => (q.steps.zip q.steps.tail).all fun (a,b) => testLink c bf l a b

-- Shape of the dynamic product stream, including repeated PCs.
def stream (v : Wave α) (lane d : Nat) (es : List Visit) :=
  es.flatMap fun e => pairs v e.2 e.1.a e.1.b lane d

theorem count (v : Wave α) (lane d : Nat) (es : List Visit) :
    (stream v lane d es).length = 16 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (pairs v _ _ _ lane d ++ stream v lane d es).length = _
    rw [List.length_append,ih,List.length_cons]
    simp only [pairs,List.length_map,List.length_range]
    omega

-- Integer specialization for exact arithmetic. The general theorem
-- above makes no commutativity or associativity assumption on mac.
def exactMac (c : Int) (xs : List (Int × Int)) := c + (xs.map fun p => p.1 * p.2).sum

theorem exactStream (v : Wave Int) (lane d : Nat) (es : List Visit) (init : Int) :
    es.foldl (issueAt v exactMac lane d) init =
      init + ((stream v lane d es).map fun p => p.1 * p.2).sum := by
  induction es generalizing init with
  | nil => simp [stream]
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    simp [issueAt,exactMac,stream,List.sum_append,Int.add_assoc]

end Hcu.Attention.DynamicChain
