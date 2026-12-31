import Hcu.Check.DeltaUse

namespace Hcu.Attention.QBias

open Raw WidePack CausalFlow CausalPath CausalSource
open QueryStats (Site enabled row load)

-- In this wave the LSE path can be narrowed only for the specific
-- load whose branch predicate we have established.
def window (s : Site) (p : Pred) :=
  p.modify (load s+1) fun incoming => incoming.filter (· != load s-2)

variable {g : Sync.Graph} {c : Code} {s : Site} {i j k w t h : Nat} {xs : Hist}

theorem contains {p} (cover : Covers p g) (active : enabled s w = true)
    {n} (node : g[i]? = some n) (edge : Exec.Edges n j)
    (step : permitted .dq 0 w i j = true) : i ∈ pred (window s p) j := by
  have mem := cover i j n node edge
  have bound : j < p.size := by
    apply Decidable.byContradiction
    intro bad
    simp [pred,getElem?_neg p j bad] at mem
  rw [pred,getElem?_pos (window s p) j (by simpa [window] using bound),Option.getD_some]
  rw [pred,getElem?_pos p j bound,Option.getD_some] at mem
  unfold window
  by_cases eq : load s+1 = j
  · subst j
    rw [Array.getElem_modify_self]
    refine List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr ?_⟩
    intro bad
    subst i
    rcases s with ⟨(_|_),(_|_)⟩ <;>
      simp only [enabled] at active <;>
      simp [permitted,side,statGate,load,QueryStats.atPC,active] at step
  · rw [Array.getElem_modify_of_ne eq]
    exact mem

-- Input register numbers 0..127 are scalar. VCC is a pair.
def stable (c : Code) (i r : Nat) :=
  preserved c i r && (r != 106 || preserved c i 107)

structure Link where
  src : Nat
  usePC : Nat
  reg : Nat
  deriving Repr

def link (c : Code) (p : Pred) (d : Link) :=
  let x := demand p (fixed d.usePC 0 0 d.src)
  x.contains d.usePC && !x.contains 0 &&
    x.toList.all fun j => (pred p j).all fun i =>
      i == d.src || (x.contains i && stable c i d.reg)

def literal (s : Site) := if s.alt then 2596 else 701
def scalar (s : Site) := if s.alt then 7 else 13
def mul (s : Site) := (if s.alt then 2599 else 706) + 6*s.second.toNat
def cmp (s : Site) := if s.alt then (if s.second then 2609 else 2603)
                      else (if s.second then 720 else 710)
def sel (s : Site) := if s.alt then (if s.second then 2617 else 2608)
                      else (if s.second then 729 else 717)
def copy (s : Site) := (if s.alt then 2669 else 778) + s.second.toNat
def valueReg (s : Site) := 4+s.second.toNat
def prodReg (s : Site) := if s.second then 4 else 8
def bias (s : Site) := 194+2*s.second.toNat
def links (s : Site) : List Link :=
  [⟨load s,mul s,256+valueReg s⟩,⟨load s,cmp s,256+valueReg s⟩,
   ⟨literal s,cmp s,scalar s⟩,⟨mul s,sel s,256+prodReg s⟩,⟨cmp s,sel s,106⟩,
   ⟨sel s,copy s,256+bias s⟩]

-- The checked slice is valid on every such execution, including
-- histories that return to the same use from a loop backedge.
def Reached (c : Code) (g : Sync.Graph) (s : Site) (d : Link) :=
  ∀ w, enabled s w = true → ∀ xs, Walk g .dq 0 w d.usePC xs →
    ∃ gap ys, xs = gap ++ d.src::ys ∧ Walk g .dq 0 w d.src ys ∧
      ∀ i ∈ gap, stable c i d.reg = true

theorem reached {d p} (cover : Covers p g) (ok : link c (window s p) d = true) :
    Reached c g s d := by
  let seen := demand (window s p) (fixed d.usePC 0 0 d.src)
  change (seen.contains d.usePC && !seen.contains 0 &&
    seen.toList.all (fun j => (pred (window s p) j).all fun i =>
      i == d.src || (seen.contains i && stable c i d.reg))) = true at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    Std.HashSet.mem_toList,Std.HashSet.contains_iff_mem] at ok
  intro w active xs path
  suffices aux : ∀ pc xs, Walk g .dq 0 w pc xs → pc ∈ seen →
      ∃ gap ys, xs = gap ++ d.src::ys ∧ Walk g .dq 0 w d.src ys ∧
      ∀ i ∈ gap, stable c i d.reg = true from aux _ _ path ok.1.1
  intro pc x trace
  induction trace with
  | start =>
    intro mem
    have absent := ok.1.2
    rw [Std.HashSet.contains_iff_mem.mpr mem] at absent
    contradiction
  | @next i j n ys prior node edge step ih =>
    intro hj
    have prev := ok.2 j hj i (contains cover active node edge step)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Std.HashSet.contains_iff_mem] at prev
    rcases prev with rfl|⟨mem,safe⟩
    · exact ⟨[],ys,rfl,prior,by simp⟩
    obtain ⟨u,v,eq,hv,keep⟩ := ih mem
    refine ⟨i::u,v,by rw [eq]; rfl,hv,?_⟩
    simpa using And.intro safe keep

theorem propagate {α : Type} {r src : Nat} (pc : Walk g .dq 0 w j xs)
    (yes : enabled s w = true) (reach : Reached c g s ⟨src,j,r⟩)
    (obs : Hist → α)
    (frame : ∀ i x, Arrive g i x → stable c i r = true → obs (i::x) = obs x) :
    ∃ ys gap, Walk g .dq 0 w src ys ∧ xs = gap ++ src::ys ∧ obs xs = obs (src::ys) := by
  obtain ⟨gap,ys,eq,step,keep⟩ := reach w yes xs pc
  change xs = gap ++ src::ys at eq
  refine ⟨ys,gap,step,eq,?_⟩
  subst xs
  have path := arrive pc
  change ∀ i ∈ gap, stable c i r = true at keep
  clear pc reach step
  induction gap generalizing j with
  | nil => rfl
  | cons i rest ih =>
    have here : Arrive g i (rest ++ src::ys) := earlier path (a:=[]) rfl
    rw [List.cons_append,frame i _ here (keep i (by simp))]
    exact ih here (fun k mem => keep k (by simp [mem]))

def scaleWord := 0xbfb8aa3b
def negInf := 0xff800000
def source (s : Site) (r : Nat) := if r == bias s then sel s else copy s

def encoded (word : Nat) (c : Code) (s : Site) :=
  c[literal s]? == some (two (0xbe8000ff+65536*scalar s) negInf) &&
  c[mul s]? == some (two (0x0a0000ff+131072*prodReg s+512*valueReg s) word) &&
  c[cmp s]? == some (0x7c9a0000+512*valueReg s+scalar s) &&
  c[sel s]? == some (binary 0 (bias s) 9 (prodReg s)) &&
  c[copy s]? == some (0x7e000300+131072*(bias s+1)+bias s)

def waited (a : QueueAge.Code) (s : Site) (i : Nat) :=
  load s < a.size && i < a.size && a[load s]!.kind == 1 &&
    a[i]!.refs &&& a[load s]!.dest != 0

def acceptsSite (coeff : Site → Nat) (c : Code) (p : Pred) (l : Reconverge.Labels) (a : QueueAge.Code) (s : Site) :=
  coeff s < radix && encoded (coeff s) c s && (links s).all (link c (window s p)) &&
    [mul s,cmp s,sel s,copy s].all (fun i => decide (Reconverge.label l i = .full)) &&
    waited a s (mul s) && waited a s (cmp s)

def demandFor (s : Site) (f : Flow) : Link := ⟨source s f.bias,f.affine,256+f.bias⟩
def routed (c : Code) (p : Pred) (s : Site) (f : Flow) :=
  (f.bias == bias s || f.bias == bias s+1) && link c (window s p) (demandFor s f)

def accepts (coeff : Site → Nat) (c : Code) (fs : List Flow) (l : Reconverge.Labels) (a : QueueAge.Code) :=
  (Sync.graph c).any fun g =>
    let p := parents g
    CausalSource.covers p g && VMHistory.bound c g a && QueryStats.sites.all (acceptsSite coeff c p l a) &&
      fs.all fun f => (DeltaUse.slots true).all fun r =>
        !DeltaUse.same c true r f || routed c p (DeltaUse.site r) f

variable {α : Type} {v : CausalFlow.State α} {o : Ops α}

-- One bit of VCC per lane. The scalar instruction writes raw bits.
-- The comparison and multiplication rules consume the encoded immediate
-- or register operands and are independent of their use in Attention.
structure Machine (c : Code) (g : Sync.Graph) (v : CausalFlow.State α)
    (imm : Nat → α) (neq : Nat → α → Bool) (o : Ops α)
    (sg : Hist → Nat → Nat) (cc : Hist → Bool) : Prop where
  alu : Sem c g o v
  scalarFrame : ∀ i x r, Arrive g i x → stable c i r = true → sg (i::x) r = sg x r
  flagFrame : ∀ i x, Arrive g i x → stable c i 106 = true → cc (i::x) = cc x
  set : ∀ i x r u, r < 104 → u < radix → Arrive g i x →
    c[i]? = some (two (0xbe8000ff+65536*r) u) → sg (i::x) r = u
  times : ∀ i x d r u, d < 256 → r < 256 → u < radix → Arrive g i x → Needs g i c →
    c[i]? = some (two (0x0a0000ff+131072*d+512*r) u) →
    v (i::x) d 2 = o.mul (imm u) (v x r 2)
  test : ∀ i x r k, r < 256 → k < 104 → Arrive g i x → Needs g i c →
    c[i]? = some (0x7c9a0000+512*r+k) → cc (i::x) = neq (sg x k) (v x r 2)
  select : ∀ i x d r y, d < 256 → r < 256 → y < 256 → Arrive g i x → Needs g i c →
    c[i]? = some (binary 0 d r y) → cc x = true → v (i::x) d 2 = v x y 2
  move : ∀ i x d r, d < 256 → r < 256 → Arrive g i x → Needs g i c →
    c[i]? = some (0x7e000300+131072*d+r) → v (i::x) d 2 = v x r 2

variable {imm : Nat → α} {neq : Nat → α → Bool} {sg : Hist → Nat → Nat} {cc : Hist → Bool}

def Access (c : Code) (g : Sync.Graph) (s : Site) (t h b p : Nat) :=
  ∃ l m u, QueryStats.Scalar.outcome c g h s.alt 0 256 = some (l,m) ∧
    QueryStats.pointer c s false t = some u ∧ Address.Holds (QueryStats.Scalar.bind b l) u p

def Retires (c : Code) (g : Sync.Graph) (t h b : Nat) (v : CausalFlow.State α)
    (M : Nat → α) :=
  ∀ s ∈ QueryStats.sites, WaveMachine.qLive t s.alt s.second = true →
    ∀ l i gap p, Walk g .dq 0 (t/64) i (gap ++ load s::l) →
    VMHistory.Drained c gap → Access c g s t h b p →
    v (load s::l) (valueReg s) 2 = M p

def CheckedAt (word : Nat) (c : Code) (g : Sync.Graph) (s : Site) :=
  word < radix ∧ encoded word c s = true ∧ (∀ d ∈ links s, Reached c g s d) ∧
    (∀ i ∈ [mul s,cmp s,sel s,copy s], Needs g i c) ∧
    DeltaUse.Synced c g (mul s) (load s) ∧ DeltaUse.Synced c g (cmp s) (load s)

theorem atSite {a l p} {coeff : Site → Nat} (cover : Covers p g)
    (ex : ∀ i, Reconverge.label l i = .full → Needs g i c)
    (sync : VMHistory.bound c g a = true) (safe : QueueAge.Safe a)
    (ok : acceptsSite coeff c p l a s = true) : CheckedAt (coeff s) c g s := by
  simp only [acceptsSite,waited,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨le,words⟩,delivery⟩,full⟩,⟨⟨⟨_,_⟩,kind⟩,ma⟩⟩,_,ca⟩ := ok
  exact ⟨le,words,fun d hd => reached cover (delivery d hd),fun i hi => ex i (full i hi),
    fun _ _ => VMHistory.discharged sync safe kind ma,
    fun _ _ => VMHistory.discharged sync safe kind ca⟩

theorem vg {r src} (pc : Walk g .dq 0 w j xs) (yes : enabled s w = true)
    (reach : Reached c g s ⟨src,j,256+r⟩) (sem : Sem c g o v) :
    ∃ ys gap, Walk g .dq 0 w src ys ∧ xs = gap ++ src::ys ∧
      v xs r 2 = v (src::ys) r 2 := by
  exact propagate pc yes reach (fun y => v y r 2)
    (fun i y h keep => sem.frame i y r 2 h ((Bool.and_eq_true _ _).mp keep).1)

theorem observed {M b p}
    (pc : Walk g .dq 0 (t/64) j xs) (yes : enabled s (t/64) = true)
    (reach : Reached c g s ⟨load s,j,256+valueReg s⟩) (sem : Sem c g o v)
    (on : WaveMachine.qLive t s.alt s.second = true) (mem : s ∈ QueryStats.sites)
    (done : DeltaUse.Synced c g j (load s))
    (ret : Retires c g t h b v M) (access : Access c g s t h b p) :
    v xs (valueReg s) 2 = M p := by
  obtain ⟨l,gap,_,eq,reg⟩ := vg pc yes reach sem
  subst xs
  exact reg.trans (ret s mem on l j gap p pc (done gap l (arrive pc)) access)

theorem chosen {M b p}
    {word : Nat} (ck : CheckedAt word c g s) (pc : Walk g .dq 0 (t/64) (sel s) xs)
    (yes : enabled s (t/64) = true) (on : WaveMachine.qLive t s.alt s.second = true)
    (mem : s ∈ QueryStats.sites) (mach : Machine c g v imm neq o sg cc)
    (ret : Retires c g t h b v M) (access : Access c g s t h b p)
    (finite : neq negInf (M p) = true) :
    v (sel s::xs) (bias s) 2 = o.mul (imm word) (M p) := by
  obtain ⟨le,words,delivery,full,time,compare⟩ := ck
  simp only [encoded,Bool.and_eq_true,beq_iff_eq] at words
  obtain ⟨⟨⟨⟨lit,product⟩,test⟩,select⟩,_⟩ := words
  have sr : scalar s < 104 := by unfold scalar; split <;> decide
  have vr : valueReg s < 256 := by unfold valueReg; cases s.second <;> decide
  have pr : prodReg s < 256 := by unfold prodReg; split <;> decide
  have br : bias s < 256 := by unfold bias; cases s.second <;> decide
  obtain ⟨u,_,cu,_,predEq⟩ := propagate pc yes
    (delivery ⟨cmp s,sel s,106⟩ (by simp [links])) cc mach.flagFrame
  obtain ⟨z,_,cz,_,litEq⟩ := propagate cu yes
    (delivery ⟨literal s,cmp s,scalar s⟩ (by simp [links])) (fun x => sg x (scalar s))
    (fun i x a b => mach.scalarFrame i x _ a b)
  have left := litEq.trans (mach.set _ _ _ negInf sr (by decide) (arrive cz) lit)
  have right := observed cu yes (delivery _ (by simp [links])) mach.alu on mem compare ret access
  have flag : cc xs = true := by
    rw [predEq,mach.test _ _ _ _ vr sr (arrive cu) (full _ (by simp)) test,left,right]
    exact finite
  obtain ⟨m,_,cm,_,eq⟩ := vg (r:=prodReg s) (src:=mul s) pc yes
    (delivery _ (by simp [links])) mach.alu
  have arg := observed cm yes (delivery _ (by simp [links])) mach.alu on mem time ret access
  rw [mach.select _ _ _ 9 _ br (by decide) pr (arrive pc) (full _ (by simp)) select flag,
      eq,mach.times _ _ _ _ word pr vr le (arrive cm) (full _ (by simp)) product,arg]

theorem toAffine {M b p} {f : Flow}
    {word : Nat} (ck : CheckedAt word c g s) (pc : Walk g .dq 0 (t/64) f.affine xs)
    (routes : f.bias = bias s ∨ f.bias = bias s+1)
    (edge : Reached c g s (demandFor s f))
    (yes : enabled s (t/64) = true) (on : WaveMachine.qLive t s.alt s.second = true)
    (mem : s ∈ QueryStats.sites) (mach : Machine c g v imm neq o sg cc)
    (ret : Retires c g t h b v M) (access : Access c g s t h b p)
    (finite : neq negInf (M p) = true) :
    v xs f.bias 2 = o.mul (imm word) (M p) := by
  obtain ⟨u,_,cu,_,reg⟩ := vg (r:=f.bias) (src:=source s f.bias) pc yes edge mach.alu
  rw [reg]
  rcases routes with even|odd
  · rw [even] at cu ⊢
    simp only [source,beq_self_eq_true,↓reduceIte] at cu ⊢
    exact chosen ck cu yes on mem mach ret access finite
  rw [odd] at cu ⊢
  simp [source] at cu ⊢
  have br : bias s+1 < 256 := by unfold bias; cases s.second <;> decide
  have mv := ((Bool.and_eq_true _ _).mp ck.2.1).2
  obtain ⟨z,_,tr,_,val⟩ := vg (r:=bias s) (src:=sel s) cu yes
    (ck.2.2.1 _ (by simp [links])) mach.alu
  rw [mach.move _ _ _ (bias s) br (by omega) (arrive cu) (ck.2.2.2.1 _ (by simp))
      (beq_iff_eq.mp mv),val]
  exact chosen ck tr yes on mem mach ret access finite

def Memory (c : Code) (g : Sync.Graph) (s : Site) (t h b : Nat) :=
  let a := QueryStats.pos b h (row s t) false
  Access c g s t h b a ∧ a+4 ≤ b+1032

def Delivered (coeff : Site → Nat) (c : Code) (fs : List Flow) :=
  ∃ g, Sync.graph c = some g ∧
  ∀ f ∈ fs, ∀ r ∈ DeltaUse.slots true, DeltaUse.same c true r f = true →
    let s := DeltaUse.site r
    ∀ t h b, t < 256 → h < 2 → b+1032 ≤ 2^64 → row s t < 129 →
      Memory c g s t h b ∧
      ∀ xs, Walk g .dq 0 (t/64) f.affine xs →
      ∀ (α : Type) (o : Ops α) (v : CausalFlow.State α) imm neq sg cc M,
        Machine c g v imm neq o sg cc → Retires c g t h b v M →
        let x := M (QueryStats.pos b h (row s t) false)
        neq negInf x = true →
          v xs f.bias 2 = o.mul (imm (coeff s)) x ∧
          probability o v f xs = o.exp2 (o.fma (v xs f.score 2) (v xs f.gain 2)
            (o.mul (imm (coeff s)) x))

theorem certify {coeff c fs l a} (ok : accepts coeff c fs l a = true)
    (m : Reconverge.accepts c l = true) (safe : QueueAge.Safe a)
    (address : QueryStats.Scalar.Addressed c) : Delivered coeff c fs := by
  obtain ⟨g,hg,actual⟩ := address
  simp only [Reconverge.accepts,hg] at m
  have ex : ∀ i, Reconverge.label l i = .full → Needs g i c := by
    intro i hi s reach
    have inv := Reconverge.invariant m reach
    rw [hi] at inv
    exact inv
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨edges,bound⟩,checks⟩,every⟩ := ok
  have cover := CausalSource.covered edges
  refine ⟨g,hg,?_⟩
  intro f hf r hr matched s t h b ht hh space live
  have mem : s ∈ QueryStats.sites := (DeltaUse.limits hr).2.2
  obtain ⟨l,m,u,scalar,ptr,eq,inside⟩ := actual h s t false b hh mem ht live space
  have access : Access c g s t h b (QueryStats.pos b h (row s t) false) :=
    ⟨l,m,u,scalar,ptr,eq⟩
  refine ⟨⟨access,inside⟩,?_⟩
  intro xs path α o v imm neq sg cc M sem ret x finite
  have localTest := every f hf r hr
  simp only [matched,Bool.not_true,Bool.false_or,routed,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at localTest
  obtain ⟨_,_,lane,wave,_⟩ := QueryStats.lanes (s:=s) ht
  have reg := toAffine (atSite cover ex bound safe (checks s mem)) path localTest.1
    (reached cover localTest.2) (wave live) (lane.mpr live) mem sem ret access finite
  exact ⟨reg,by unfold probability; rw [reg]⟩

#print axioms certify

def standard (_ : Site) := scaleWord
def changed (s : Site) := if s == QueryStats.lower then 0x3fb8aa3b else scaleWord
def edit (c : Code) := c.setIfInBounds 706 (two 0x0a1008ff 0x3fb8aa3b)

-- No allowed branch in the prefix can skip this FMA. This does not
-- assume that the particular witness picked by the decoder executes.
def cut (g : Sync.Graph) :=
  (List.range 1035).all fun i =>
    match g[i]! with
    | .halt => false
    | n => Exec.Targets (fun j => !nonempty .dq i j || j ≤ 1035) n

theorem prefixStep (ok : cut g = true) {n} (node : g[i]? = some n) (lt : i < 1035) :
    (match n with
    | .halt => false
    | n => Exec.Targets (fun j => !nonempty .dq i j || j ≤ 1035) n) = true := by
  obtain ⟨hi,eq⟩ := getElem?_eq_some_iff.mp node
  have test := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  rw [getElem!_pos g i hi,eq] at test
  cases n <;> exact test

theorem through (ok : cut g = true) (tr : Walk g .dq 0 w i xs) (halt : g[i]? = some .halt) :
    ∃ y, Walk g .dq 0 w 1035 y ∧ y <:+ xs := by
  suffices aux : i < 1035 ∨ ∃ y, Walk g .dq 0 w 1035 y ∧ y <:+ xs by
    apply aux.resolve_left
    intro lt
    have impossible := prefixStep ok halt lt
    exact Bool.noConfusion impossible
  clear halt
  induction tr with
  | start => exact Or.inl (by decide)
  | @next i j n x step node edge allowed ih =>
    rcases ih with lt|⟨y,path,seg⟩
    · have yes := prefixStep ok node lt
      have good : (!nonempty .dq i j || j ≤ 1035) = true := by
        cases n with
        | halt => exact Bool.noConfusion yes
        | barrier k => change j = k at edge; subst j; exact yes
        | edge a b =>
          change j = a ∨ j = b at edge
          rcases edge with rfl | rfl
          · exact ((Bool.and_eq_true _ _).mp yes).1
          · exact ((Bool.and_eq_true _ _).mp yes).2
      have take := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp allowed).1).1
      simp only [take,Bool.not_true,Bool.false_or,decide_eq_true_eq] at good
      rcases Nat.lt_or_eq_of_le good with h|rfl
      · exact Or.inl h
      exact Or.inr ⟨_,.next step node edge allowed,List.suffix_refl _⟩
    exact Or.inr ⟨y,path,seg.trans (List.suffix_cons _ _)⟩

def first : DeltaUse.Slot := ⟨false,0,0⟩

def mutation (c : Code) (qs : List Chain) (fs : List Flow) (l : Reconverge.Labels) (a : QueueAge.Code) :=
  let d := edit c
  Sync.graph d == Sync.graph c && (Sync.graph c).any cut && !accepts standard d fs l a &&
    accepts changed d fs l a && Reconverge.accepts d l &&
    QueryStats.accepts d && QueryStats.Scalar.accepts d && CausalFlow.accepts d qs fs l &&
    fs.any fun f => f.affine == 1035 && DeltaUse.same d true first f && DeltaUse.same c true first f

def Fault (c : Code) (qs : List Chain) (fs : List Flow) (l : Reconverge.Labels) (a : QueueAge.Code) :=
  let d := edit c
  accepts standard d fs l a = false ∧ Delivered changed d fs ∧ CausalFlow.Certified d qs fs ∧
  ∃ g f, Sync.graph c = some g ∧ Sync.graph d = some g ∧ f ∈ fs ∧ f.affine = 1035 ∧
    DeltaUse.same d true first f = true ∧ DeltaUse.same c true first f = true ∧
    ∀ w i xs, Walk g .dq 0 w i xs → g[i]? = some .halt →
      ∃ y, Walk g .dq 0 w f.affine y ∧ y <:+ xs

theorem fault {qs fs l a} (ok : mutation c qs fs l a = true) (safe : QueueAge.Safe a) :
    Fault c qs fs l a := by
  simp only [mutation,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Option.any_eq_true,
    List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨graph,⟨g,hg,hit⟩⟩,no⟩,variant⟩,mask⟩,abi⟩,slice⟩,flow⟩,f,hf,⟨pc,edited⟩,orig⟩ := ok
  have addr := QueryStats.Scalar.addressed (QueryStats.certify abi) (QueryStats.Scalar.formed slice)
  refine ⟨no,certify variant mask safe addr,CausalFlow.certify flow mask,g,f,hg,graph.trans hg,
    hf,pc,edited,orig,?_⟩
  rw [pc]
  exact fun _ _ _ => through hit

#print axioms fault

end Hcu.Attention.QBias
