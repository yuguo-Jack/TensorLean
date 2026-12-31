import Hcu.Check.Accumulator

namespace Hcu.Attention.StoreValue
open Raw CausalSource CausalFlow Accumulator WidePack DynamicChain

-- A store reads two BF16 conversions. Look for an optional SGPR × VGPR
-- multiply in the straight-line masked part of the epilogue. All other
-- arithmetic, including packed forward scaling, uses the recurrence.
structure Port where
  pc : Nat
  reg : Nat
  deriving DecidableEq, Repr, Inhabited

def left (r : Pack.Route) : Port := ⟨r.left,r.x⟩
def right (r : Pack.Route) : Port := ⟨r.right,r.y⟩

def scalar (c : Code) (p : Port) (i : Nat) :=
  let w := fst c i
  w/2^25 == 5 && w/2^17%256 == p.reg && w%512 < 104 && c[i]? == some w

def site (c : Code) (p : Port) :=
  ((List.range' (p.pc-64) (min p.pc 64)).reverse.find? (scalar c p)).getD p.pc

def src (c : Code) (p : Port) :=
  let i := site c p
  if i == p.pc then p.reg else fst c i / 512 % 256

def factor (c : Code) (p : Port) := fst c (site c p)%512
def key (c : Code) (p : Port) := Key.mk (site c p) (256+src c p) true false

def extra (c : Code) (rs : List Pack.Route) :=
  rs.flatMap fun r => [key c (left r),key c (right r)]

def sameExec (c : Code) (i : Nat) :=
  match Reconverge.decode (fst c i) with
  | .keep _ | .copy _ | .flip _ => true
  | _ => false

def mulWord (dst s v : Nat) := 0x0a000000 + 2^17*dst + 512*v + s

def validPort (c : Code) (g : Sync.Graph) (stop : Nat) (p : Port) :=
  let i := site c p
  decide (i ≤ p.pc ∧ p.pc < stop ∧ p.reg < 256) &&
  linearIn g i stop &&
  (List.range' i (stop-i)).all (sameExec c) &&
  (i == p.pc ||
    (decide (factor c p < 104 ∧ src c p < 256) &&
     c[i]? == some (mulWord p.reg (factor c p) (src c p)) &&
     (List.range' (i+1) (p.pc-(i+1))).all fun j => preserved c j (256+p.reg)))

def route (c : Code) (g : Sync.Graph) (r : Pack.Route) :=
  Pack.bound c r && validPort c g r.store (left r) && validPort c g r.store (right r)

def accepts (c : Code) (l : Reconverge.Labels) (view : View) (qs : List Chain)
    (rs : List Pack.Route) :=
  match Sync.graph c with
  | none => false
  | some g =>
    let p := parents g
    let ys := extra c rs
    let s := Accumulator.visit c l view p (ys ++ roots qs)
    CausalSource.covers p g && Accumulator.check c l view qs p s &&
    ys.all s.contains && rs.all (route c g)

def allRoutes (bs : List Group) := bs.flatMap fun b => b.routes.toList

variable {g : Sync.Graph} {c : Code} {qs : List Chain} {fs : List Flow}
  {l : Reconverge.Labels} {mode : View} {bf : Bool} {stop lo i j : Nat}
  {x : Hist} {p : Port}

-- Coordinates are relative to THIS dynamic visit of the store.
def history (stop : Nat) (x : Hist) (j : Nat) := x.drop (stop-j)

def Window (g : Sync.Graph) (mode : View) (lo stop : Nat) (x : Hist) :=
  (∀ i, lo ≤ i → i ≤ stop → Path g mode false i (history stop x i)) ∧
   ∀ i, lo ≤ i → i < stop → history stop x (i+1) = i::history stop x i

theorem window (lin : linearIn g lo stop = true) (path : Path g mode false stop x) :
    Window g mode lo stop x := by
  simp only [linearIn,List.all_eq_true,List.mem_range] at lin
  have aux (j : Nat) (h : Hist) (arr : Path g mode false j h) (endp : j ≤ stop) :
      Window g mode lo j h := by
    generalize len : h.length = n
    induction n generalizing j h with
    | zero =>
      cases h with
      | cons => simp at len
      | nil =>
        cases arr.1
        refine ⟨?_, by intros; omega⟩
        intro i _ hi
        obtain rfl : i = 0 := by omega
        exact arr
    | succ n ih =>
      cases h with
      | nil => contradiction
      | cons a h =>
        by_cases fin : j ≤ lo
        · refine ⟨?_,by intros; omega⟩
          intro i lower upper
          obtain rfl : i = j := by omega
          simpa [history] using arr
        have adj : j = a+1 := by
          cases arr.1 with
          | @next _ _ nn _ _ node edge =>
            obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
            have test := lin a lt
            rw [getElem!_pos g a lt,eq] at test
            cases nn with
            | halt => contradiction
            | barrier u =>
              change j = u at edge
              have ord := of_decide_eq_true test
              omega
            | edge u v =>
              simp only [Exec.Targets,Bool.and_eq_true,decide_eq_true_eq] at test
              change j = u ∨ j = v at edge
              omega
        subst j
        have step : Path g mode false a h := Accumulator.before arr (gap:=[]) rfl
        have win := ih a h step (by omega) (by simpa using len)
        have same (i : Nat) (hi : i ≤ a) :
            history (a+1) (a::h) i = history a h i := by
          simp [history,show a+1-i = (a-i)+1 by omega]
        constructor
        · intro i low high
          by_cases eq : i = a+1
          · subst i; simpa [history] using arr
          rw [same i (by omega)]
          exact win.1 i low (by omega)
        · intro i low high
          rw [same i (by omega)]
          by_cases eq : i = a
          · subst i; simp [history]
          rw [same (i+1) (by omega),win.2 i low (by omega)]
  exact aux stop x path (Nat.le_refl _)

abbrev Word := BitVec 32
def regs (v : Wave Word) (lane stop : Nat) (x : Hist) : Pack.Regs :=
  fun i r => v lane (history stop x i) r 2

-- Lane-scoped semantics for the final SGPR × VGPR multiply. Its input
-- order is significant. The execution mask is checked up to the store.
structure Live (c : Code) (g : Sync.Graph) (v : Wave Word) (a : Scalar Word)
    (o : Ops Word) (lane : Nat) (active : Hist → Bool) : Prop where
  same : ∀ i x, Arrive g i x → sameExec c i = true → active (i::x) = active x
  mul : ∀ i x r f y, Arrive g i x → active x = true → r < 256 → f < 104 → y < 256 →
    c[i]? = some (mulWord r f y) → v lane (i::x) r 2 = o.mul (a x f) (v lane x y 2)

variable {v : Wave Word} {a : Scalar Word} {o : Ops Word} {lane : Nat}
  {active : Hist → Bool} {mac : Mac Word} {z : Word}

def readValue (c : Code) (v : Wave Word) (a : Scalar Word) (o : Ops Word) (mac : Mac Word)
    (z : Word) (lane stop : Nat) (x : Hist) (p : Port) (es : List Event) :=
  let base := value v a o mac z lane es
  if site c p = p.pc then base else o.mul (a (history stop x (site c p)) (factor c p)) base

theorem activeAt (win : Window g mode lo stop x) (start : lo ≤ stop)
    (ok : (List.range' lo (stop-lo)).all (sameExec c) = true)
    (sem : Live c g v a o lane active) (hit : active x = true) :
    active (history stop x lo) = true := by
  have step (i : Nat) (low : lo ≤ i) (high : i < stop) :
      active (history stop x (i+1)) = active (history stop x i) := by
    rw [win.2 _ low high]
    exact sem.same i _ (win.1 i low (by omega)).1
      (List.all_eq_true.mp ok i (by simp only [List.mem_range'_1]; omega))
  have aux (j : Nat) (low : lo ≤ j) (up : j ≤ stop) :
      active (history stop x j) = active (history stop x lo) := by
    induction j with
    | zero => rw [show lo = 0 by omega]
    | succ i ih =>
      by_cases eq : i+1 = lo
      · rw [eq]
      rw [step i (by omega) (by omega),ih (by omega) (by omega)]
  rw [← aux stop start (by omega)]
  simpa [history] using hit

def Formula (c : Code) (bf : Bool) (g : Sync.Graph) (l : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) (stop : Nat) (x : Hist) (p : Port) (es : List Event) :=
  Derives c bf g l qs fs true (history stop x (site c p)) (256+src c p) es ∧
  ∀ v a o mac z lane active, Local c bf g l v a o mac z → lane < 64 →
    Live c g v a o lane active → active x = true →
    regs v lane stop x p.pc p.reg = readValue c v a o mac z lane stop x p es

theorem compute {pool : Pool}
    (all : ∀ (k : Key) (xs : Hist), Path g mode k.alt k.pc xs → k ∈ pool →
      ∃ es, Derives c bf g l qs fs k.recur xs k.reg es)
    (root : key c p ∈ pool) (checked : validPort c g stop p = true)
    (arr : Path g mode false stop x) :
    ∃ es, Formula c bf g l qs fs stop x p es := by
  simp only [validPort,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨low,high,reg⟩,lin⟩,mask⟩,source⟩ := checked
  have win := window lin arr
  have start := win.1 (site c p) (by omega) (by omega)
  obtain ⟨es,der⟩ := all _ _ start root
  refine ⟨es,der,?_⟩
  intro v a o mac z lane active sem hl live hit
  have val := Accumulator.eval der sem lane hl
  change Accumulator.get v a lane (history stop x (site c p)) (256+src c p) = value v a o mac z lane es at val
  simp only [Accumulator.get,Nat.not_lt.mpr (Nat.le_add_right _ _),↓reduceIte,Nat.add_sub_cancel_left] at val
  unfold regs readValue
  dsimp only
  rcases source with same|⟨⟨⟨f,u⟩,word⟩,safe⟩
  · simpa [src,same,key] using val
  by_cases same : site c p = p.pc
  · simpa [src,same,key] using val
  rw [ite_eq_right same,← val]
  have on := activeAt win (by omega) mask live hit
  have step (i : Nat) (early : site c p < i) (late : i < p.pc) :
      v lane (history stop x (i+1)) p.reg 2 = v lane (history stop x i) p.reg 2 := by
    rw [win.2 i (by omega) (by omega)]
    exact (sem.machine.alu lane hl).frame i _ _ _ (win.1 i (by omega) (by omega)).1
      (List.all_eq_true.mp safe _ (by simp only [List.mem_range'_1];omega))
  have carry (j : Nat) (lo : site c p < j) (hi : j ≤ p.pc) :
      v lane (history stop x j) p.reg 2 = v lane (history stop x (site c p+1)) p.reg 2 := by
    induction j with
    | zero => omega
    | succ i ih =>
      by_cases eq : i = site c p
      · rw [eq]
      rw [step i (by omega) (by omega),ih (by omega) (by omega)]
  rw [carry p.pc (by omega) (by omega),win.2 _ (by omega) (by omega)]
  exact live.mul _ _ _ _ _ start.1 on reg f u word

-- The forward epilogue has a scalar-VGPR and a packed alternative.
-- Prove that skipping both violates the local mask and branch rules.
def maskReg (c : Code) (b : Nat) := fst c b % 256

def gate (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) (skip join exit : Nat) :=
  let r := maskReg c join
  decide (0 < skip ∧ r < 103 ∧ r%2 = 0 ∧ exit ≠ join+2) &&
    linearIn g (skip-1) skip &&
    c[skip-1]? == some (0xbe8001c1+65536*r) &&
    fst c skip/65536 == 0xbf85 &&
    c[join]? == some (0x86807e00+65537*r) &&
    fst c (join+1)/65536 == 0xbf84 && decide (Reconverge.label l join = .full)

def cut (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) : View → Bool
  | .norm s b e => gate c g l s b e
  | _ => true

structure Flags (c : Code) (g : Sync.Graph) (log : Hist) where
  pair : Hist → Nat → BitVec 64
  exec : Hist → Reconverge.State
  scc : Hist → Bool
  state : ∀ pc h, Arrive g pc h → Reconverge.Reaches c g pc (exec h)
  ones : ∀ pc h r, Arrive g pc h → r < 103 → r%2 = 0 →
    c[pc]? = some (0xbe8001c1+65536*r) → pair (pc::h) r = -1
  preserve : ∀ pc h r, Arrive g pc h → fst c pc/65536 = 0xbf85 →
    pair (pc::h) r = pair h r
  test : ∀ pc h r, Arrive g pc h → r < 103 → r%2 = 0 →
    c[pc]? = some (0x86807e00+65537*r) →
    scc (pc::h) = ((pair h r &&& (exec h).active) != 0)
  jump : ∀ pc j h gap, log = gap ++ j::pc::h → fst c pc/65536 = 0xbf84 →
    scc h = true → j = pc+1

theorem noSkip {s b e}
    (words : gate c g l s b e = true) (exec : ∀ i, Reconverge.label l i = .full → Needs g i c)
    (tr : Arrive g stop x) (f : Flags c g (stop::x)) :
    Feasible s b e (stop::x) := by
  simp only [gate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at words
  obtain ⟨⟨⟨⟨⟨⟨⟨pos,lt,even,diff⟩,lin⟩,init⟩,cond⟩,bits⟩,branch⟩,full⟩ := words
  intro gap rest both
  have ab : Arrive g b (s::rest) := by
    cases gap with
    | nil =>
      have eq := (List.cons.inj both).2
      exact earlier tr (a:=[b+1]) eq
    | cons t gap =>
      have eq := (List.cons.inj both).2
      exact earlier tr (a:=gap++[e,b+1]) (by simp [eq])
  have as : Arrive g s rest := earlier ab (a:=[]) rfl
  have win := window (mode:=.ordinary) lin (x:=rest) ⟨as,True.intro⟩
  have eq := win.2 (s-1) (Nat.le_refl _) (by omega)
  rw [Nat.sub_add_cancel pos] at eq
  have ident : history s rest s = rest := by simp [history]
  rw [ident] at eq
  have init' := f.ones _ _ _ (win.1 (s-1) (Nat.le_refl _) (by omega)).1 lt even init
  have saved := f.preserve _ _ (maskReg c b) as cond
  have reset : f.pair rest (maskReg c b) = -1 := by
    exact (congrArg (fun xs => f.pair xs (maskReg c b)) eq).trans init'
  have all := exec b full _ (f.state _ _ ab)
  have cmp := f.test _ _ _ ab lt even bits
  rw [saved,reset,all] at cmp
  have step := f.jump (b+1) e (b::s::rest) gap both branch (by rw [cmp]; decide)
  exact diff step

def Execution (c : Code) (g : Sync.Graph) (stop : Nat) (x : Hist) : View → Prop
  | .ordinary => Arrive g stop x
  | .query => ∃ a w t, CausalK.Trace g .dq a w t stop x
  | .norm _ _ _ => Arrive g stop x ∧ Nonempty (Flags c g (stop::x))

theorem start (ok : cut c g l mode = true)
    (exec : ∀ i, Reconverge.label l i = .full → Needs g i c)
    (h : Execution c g stop x mode) : Path g mode false stop x := by
  cases mode with
  | ordinary => exact ⟨h,True.intro⟩
  | query =>
    obtain ⟨_,_,_,p⟩ := h
    exact fromCounter p
  | norm s b e =>
    obtain ⟨path,⟨f⟩⟩ := h
    exact ⟨path,noSkip ok exec path f,by simp [Clear]⟩

def Certified (c : Code) (l : Reconverge.Labels) (mode : View) (qs : List Chain)
    (fs : List Flow) (rs : List Pack.Route) :=
  ∃ g, Sync.graph c = some g ∧ ∀ r ∈ rs, Pack.Payload c r ∧
    ∀ x, Execution c g r.store x mode → ∃ low high,
      Formula c true g l qs fs r.store x (left r) low ∧
      Formula c true g l qs fs r.store x (right r) high ∧
      ∀ v a o mac z lane active conv, Local c true g l v a o mac z → lane < 64 →
        Live c g v a o lane active → active x = true →
        Pack.Sem c (regs v lane r.store x) conv r →
        v lane x r.data 2 =
          conv (readValue c v a o mac z lane r.store x (right r) high) ++
          conv (readValue c v a o mac z lane r.store x (left r) low)

def check (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (rs : List Pack.Route) :=
  accepts c l mode qs rs && (Sync.graph c).any fun g => cut c g l mode

theorem certify {rs : List Pack.Route} (ok : check c l mode qs rs = true)
    (exec : Reconverge.accepts c l = true)
    (dynamic : DynamicChain.Certified c true qs fs) : Certified c l mode qs fs rs := by
  obtain ⟨g,hg,dyn⟩ := dynamic
  simp only [check,accepts,hg,Bool.and_eq_true,Option.any_some] at ok
  obtain ⟨⟨⟨⟨graph,seed⟩,roots⟩,cases⟩,gate⟩ := ok
  simp only [Reconverge.accepts,hg] at exec
  have full : ∀ i, Reconverge.label l i = .full → Needs g i c := by
    intro i h state reached
    have inv := Reconverge.invariant exec reached
    rw [h] at inv
    exact inv
  have all := expand dyn (covered graph) seed
  refine ⟨g,hg,?_⟩
  intro r hr
  have passed := List.all_eq_true.mp cases r hr
  simp only [route,Bool.and_eq_true] at passed
  have payload := Pack.payload passed.1.1
  refine ⟨payload,?_⟩
  intro x run
  have arr := start gate full run
  simp only [List.all_eq_true,Std.HashSet.contains_iff_mem] at roots
  obtain ⟨low,L⟩ := compute all (roots (key c (left r)) (List.mem_flatMap.mpr
    ⟨r,hr,by simp⟩)) passed.1.2 arr
  obtain ⟨high,R⟩ := compute all (roots (key c (right r)) (List.mem_flatMap.mpr
    ⟨r,hr,by simp⟩)) passed.2 arr
  refine ⟨low,high,L,R,?_⟩
  intro v a o mac z lane active conv localISA hl live hit cast
  have valid := payload.2.2 _ _ cast
  have lowEq := L.2 _ _ _ _ _ _ _ localISA hl live hit
  have highEq := R.2 _ _ _ _ _ _ _ localISA hl live hit
  rw [← highEq,← lowEq]
  simpa only [regs,history,Nat.sub_self,List.drop_zero,left,right] using valid

#print axioms window
#print axioms noSkip
#print axioms compute
#print axioms certify

-- Without the counter or mask rule the syntactic double bypass is
-- still in the CFG. No missing definition may be filled with zero.
def rejects (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (rs : List Pack.Route) :=
  match mode with
  | .ordinary => true
  | .query => !accepts c l .ordinary qs rs
  | .norm s b e =>
    !accepts c l .ordinary qs rs &&
    (Sync.graph c).any fun g =>
      !gate c g (l.set! b .free) s b e &&
      [s-1,s,b,b+1].all fun i => !gate (c.set! i 0xbf800000) g l s b e

end Hcu.Attention.StoreValue
