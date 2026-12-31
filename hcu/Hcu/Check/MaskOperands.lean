import Hcu.Check.MaskGate

namespace Hcu.Attention.MaskOperands
open Raw CausalFlow WidePack StoreValue
open CausalPath (gate groups Kind)
open MaskGate (site link safe full)

-- Locations in the projected file are SGPRs, 256+VGPRs, and
-- 512+spill lane. A tree describes definitions, never their values.
inductive Input
  | thread | block | length | tiles
  deriving DecidableEq, Repr

inductive Unary
  | shr | low | high | upper (n : Nat)
  | inv | shl (n : Nat) | asr (n : Nat) | lsr (n : Nat)
  | inc (n : Nat) | save | load
  deriving Repr, DecidableEq

inductive Binary
  | add | sub | merge
  deriving Repr, DecidableEq

inductive Tree
  | entry (r : Nat) (s : Input)
  | cut (r : Nat) (s : Input)
  | one (p r : Nat) (op : Unary) (a : Tree)
  | two (p r : Nat) (op : Binary) (a b : Tree)
  deriving Repr

def reg : Tree → Nat
  | .entry r _ | .cut r _ | .one _ r .. | .two _ r .. => r

def datum (x t : Nat) : Input → Nat
  | .block => x
  | .thread => t
  | .length => 129
  | .tiles => 3

def unary (v : Nat) : Unary → Nat
  | .shr => v >>> 2
  | .low => 15 &&& v
  | .high => 48 &&& v
  | .upper n => n ||| v
  | .inv => radix-1-v
  | .shl n => (v <<< n)%radix
  | .asr n => ((CausalTail.signed v >>> n) % (radix : Int)).toNat
  | .lsr n => v >>> n
  | .inc n => (v+n)%radix
  | .save | .load => v

def binary (a b : Nat) : Binary → Nat
  | .add => (a+b)%radix
  | .sub => (a+radix-b)%radix
  | .merge => a ||| b

def value (x t : Nat) : Tree → Nat
  | .entry _ s | .cut _ s => datum x t s
  | .one _ _ op a => unary (value x t a) op
  | .two _ _ op a b => binary (value x t a) (value x t b) op

def vop (op d a b : Nat) := op*2^25+(d-256)*2^17+(b-256)*512+a
def sop (op d a b : Nat) := op*65536+d*65536+b*256+a
def vg (r : Nat) := 256 ≤ r && r < 512

def single (k : Kind) (d a : Nat) (op : Unary) : Option Nat := do
  match op with
  | .shr | .low | .high | .upper _ =>
    guard (vg d && vg a)
    match op with
    | .shr => return vop 16 d 130 a
    | .low => return vop 19 d 143 a
    | .high => return vop 19 d 176 a
    | .upper n => guard (n ≤ 64); return vop 20 d (128+n) a
    | _ => none
  | .save =>
    guard (k != .out && 512 ≤ d && d < 576 && a < 104)
    return CausalGrad.saveSlot (MaskGate.spill k) (d-512) a
  | .load =>
    guard (k != .out && 512 ≤ a && a < 576 && d < 104)
    return CausalGrad.loadSlot (MaskGate.spill k) (a-512) d
  | _ =>
    guard (d < 104 && a < 104)
    match op with
    | .inv => return sop 0xbe80 d a 4
    | .shl n => guard (n < 32); return sop 0x8e00 d a (128+n)
    | .lsr n => guard (n < 32); return sop 0x8f00 d a (128+n)
    | .asr n => guard (n < 32); return sop 0x9000 d a (128+n)
    | .inc n =>
      guard (n < radix)
      if n ≤ 64 then return sop 0x8100 d a (128+n)
      return Raw.two (sop 0x8100 d a 255) n
    | _ => none

def double (d a b : Nat) (op : Binary) : Option Nat := do
  if op == .merge then
    guard (vg d && vg a && vg b)
    return vop 20 d a b
  guard (d < 104 && a < 104 && b < 104)
  return sop (if op == .add then 0x8100 else 0x8180) d a b

open Tree

def rowWith (n : Nat) (k : Kind) (i : Nat) : Tree :=
  let t := entry 256 .thread
  let make := fun p a q b j d r u =>
    Tree.two r u .merge (one j d .high (one p a .shr t)) (one q b .low t)
  match k with
  | .out => make 231 257 226 258 234 259 237 322
  | .dq =>
    let a := if i < 2 then make 400 467 404 469 408 268 497 262
      else make 2319 467 2323 469 2327 268 2410 262
    if i%2 == 1 then one (if i < 2 then 542 else 2445) 262 (.upper n) a else a
  | .kv =>
    if i < 2 then make 425 299 429 267 433 268 745 409
    else make 2377 299 2389 266 2393 267 2653 408

def row := rowWith 64

def sub (p d a : Nat) (b : Tree) := Tree.two p d .sub (cut a .length) b

def left (k : Kind) (i : Nat) : Tree :=
  let id := entry 6 .block
  match k with
  | .out =>
    let tile := Tree.two 25 56 .add (cut 9 .tiles) (one 20 4 .inv (entry 8 .block))
    sub 290 37 33 (one 190 35 (.shl 6) tile)
  | .dq =>
    if i < 2 then sub 529 1 81 (one 143 0 (.shl 7) id)
    else
      let a := one 1971 0 (.inc 127) (cut 57 .length)
      let b := one 1973 1 (.lsr 25) (one 1972 1 (.asr 31) a)
      let n := one 1975 4 (.asr 7) (Tree.two 1974 0 .add a b)
      let tile := Tree.two 1977 4 .add n (one 1976 0 .inv (cut 6 .block))
      sub 2419 12 95 (one 2081 52 (.shl 7) tile)
  | .kv =>
    if i < 2 then sub 746 0 66 (one 165 56 (.shl 6) id)
    else
      let n := one 2031 78 .load (one 170 560 .save (cut 46 .length))
      let x := one 2027 67 .load (one 172 562 .save id)
      let a := one 2036 0 (.inc 63) n
      let b := one 2040 1 (.lsr 26) (one 2038 1 (.asr 31) a)
      let t := one 2043 4 (.asr 6) (Tree.two 2041 0 .add a b)
      let tile := Tree.two 2044 4 .add t (one 2042 1 .inv x)
      sub 2654 0 59 (one 2144 46 (.shl 6) tile)

-- Restrict cut points to named ABI or shape words. In particular no
-- cut may provide the result of an address computation or a compare.
def initial (k : Kind) (r : Nat) (s : Input) :=
  (r == 256 && s == .thread) || (r == (if k == .out then 8 else 6) && s == .block)

def boundary (k : Kind) (j r : Nat) (s : Input) :=
  match k with
  | .out => [(25,9,Input.tiles),(290,33,.length)].contains (j,r,s)
  | .dq => [(529,81,Input.length),(1971,57,.length),(1976,6,.block),(2419,95,.length)].contains (j,r,s)
  | .kv => [(746,66,Input.length),(170,46,.length),(2654,59,.length)].contains (j,r,s)

def tracked (k : Kind) (r : Nat) :=
  r < 104 || vg r || (k != .out && 512 ≤ r && r < 576)

def valid (l : Reconverge.Labels) (k : Kind) (c : Code) (g : Sync.Graph) (j : Nat) : Tree → Bool
  | .cut r s => boundary k j r s
  | .entry r s => tracked k r && initial k r s && safe k c 0 r && link k c g (0,j,r)
  | .one p d op a =>
    (single k d (reg a) op).any (fun w => c[p]? == some w) &&
    tracked k d && (!vg d || full l p) && link k c g (p,j,d) && valid l k c g p a
  | .two p d op a b =>
    (double d (reg a) (reg b) op).any (fun w => c[p]? == some w) &&
    tracked k d && (!vg d || full l p) && link k c g (p,j,d) && valid l k c g p a && valid l k c g p b

def checkWith (n : Nat) (l : Reconverge.Labels) (k : Kind) (c : Code) (g : Sync.Graph) (i : Nat) :=
  let s := site k i
  (reg (left k i) == s.a && reg (rowWith n k i) == 256+s.v) &&
    valid l k c g s.cmp (left k i) && valid l k c g s.cmp (rowWith n k i)

def check := checkWith 64

def restore (c : Code) (g : Sync.Graph) :=
  CausalGrid.checked true c g (0,1976,6) &&
    link .dq c g (0,215,6) && link .dq c g (215,1875,544) && safe .dq c 0 6 &&
    c[215]? == some (CausalGrad.saveSlot 238 32 6) &&
    c[1875]? == some (CausalGrad.loadSlot 238 32 6)

def acceptsWith (n : Nat) (c : Code) (l : Reconverge.Labels) (k : Kind) :=
  (Sync.graph c).any fun g =>
    CausalGrid.separated g 1 && decide (g[0]? = some (.edge 1 1)) &&
    (k != .dq || restore c g) && (List.range (groups k)).all (checkWith n l k c g)

def accepts := acceptsWith 64

abbrev File := MaskGate.File

def cmp (f : File) := MaskGate.compare f (fun y v => f y (256+v))

-- The frame and arithmetic assumptions are local one-instruction rules.
-- A full wave is required for the producing VALU, not across the gap.
structure Sem (k : Kind) (c : Code) (g : Sync.Graph) (half : Nat)
    (bits : MaskGate.Bits) (active : Hist → Bool) (f : File) : Prop where
  masks : MaskGate.Sem k c g half bits active (cmp f)
  frame : ∀ p y r, tracked k r = true → Arrive g p y → safe k c p r = true →
    f (p::y) r = f y r
  singleStep : ∀ p y d a op w, Arrive g p y → single k d a op = some w → c[p]? = some w →
    (vg d = true → active y = true) → f (p::y) d = unary (f y a) op
  doubleStep : ∀ p y d a b op w, Arrive g p y → double d a b op = some w → c[p]? = some w →
    (vg d = true → active y = true) → f (p::y) d = binary (f y a) (f y b) op

def ABI (k : Kind) (g : Sync.Graph) (x t : Nat) (xs : Hist) (f : File) :=
  (∀ r s, initial k r s = true → f [] r = datum x t s) ∧
  ∀ j y r s, Arrive g j y → (j::y) <:+ xs → boundary k j r s = true → f y r = datum x t s

variable {k : Kind} {c : Code} {g : Sync.Graph} {l : Reconverge.Labels}
  {p j r t x i half : Nat} {xs ys : Hist} {f : File}
  {bits : MaskGate.Bits} {active : Hist → Bool}

theorem keep {more y : Hist} (sem : Sem k c g half bits active f)
    (stable : ∀ i ∈ more, safe k c i r = true)
    (range : tracked k r = true) (arr : Arrive g j (more ++ p::y)) :
    Arrive g p y ∧ f (more ++ p::y) r = f (p::y) r := by
  induction more generalizing j with
  | nil =>
    cases arr with
    | next prev _ _ => exact ⟨prev,rfl⟩
  | cons i more ih =>
    cases arr with
    | next prev _ _ =>
      obtain ⟨a,b⟩ := ih (fun m hm => stable m (by simp [hm])) prev
      exact ⟨a,(sem.frame i _ r range prev (stable i (by simp))).trans b⟩

theorem transfer (sem : Sem k c g half bits active f)
    (ok : link k c g (p,j,r) = true)
    (range : tracked k r = true) (arr : Arrive g j xs) :
    ∃ y, Arrive g p y ∧ (p::y) <:+ xs ∧ f xs r = f (p::y) r := by
  obtain ⟨i,more,y,defn,cut,stable⟩ :=
    CausalTail.Path.reaching CausalTail.defines (MaskGate.need k) (safe k) ok xs arr
  simp only [CausalTail.defines,beq_iff_eq] at defn
  subst i
  subst xs
  obtain ⟨path,eq⟩ := keep sem stable range arr
  exact ⟨y,path,⟨more,rfl⟩,eq⟩

theorem first (sep : CausalGrid.separated g 1 = true) (zero : g[0]? = some (.edge 1 1))
    (arr : Arrive g 0 xs) : xs = [] := by
  have all := CausalGrid.noReturn sep arr (by decide)
  cases arr with
  | start => rfl
  | @next j _ n ys _ node edge =>
    have lt := all j (by simp)
    rw [show j = 0 by omega,zero] at node
    cases node
    change 0 = 1 ∨ 0 = 1 at edge
    omega

theorem eval (sem : Sem k c g half bits active f)
    (abi : ABI k g x t xs f) (wave : Reconverge.ok c g l = true)
    (sep : CausalGrid.separated g 1 = true) (zero : g[0]? = some (.edge 1 1))
    (tree : Tree) (ok : valid l k c g j tree = true) (arr : Arrive g j ys)
    (suf : (j::ys) <:+ xs) : f ys (reg tree) = value x t tree := by
  induction tree generalizing j ys with
  | cut r s => exact abi.2 j ys r s arr suf ok
  | entry r s =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨tr,src⟩,frame⟩,edge⟩ := ok
    obtain ⟨y,root,_,eq⟩ := transfer sem edge tr arr
    obtain rfl := first sep zero root
    exact eq.trans ((sem.frame _ _ _ tr root frame).trans (abi.1 _ _ src))
  | one p d op a ih =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨word,tr⟩,label⟩,edge⟩,ha⟩ := ok
    obtain ⟨y,visit,path,eq⟩ := transfer sem edge tr arr
    have before := path.trans ((List.suffix_cons _ _).trans suf)
    cases h : single k d (reg a) op with
    | none => simp [h] at word
    | some w =>
      simp only [h,Option.any_some,beq_iff_eq] at word
      have live : vg d = true → active y = true := by
        intro vd
        exact MaskGate.enabled sem.masks wave (by simpa only [vd,Bool.not_true,Bool.false_or] using label) visit
      rw [reg,eq,sem.singleStep _ _ _ _ _ _ visit h word live,ih ha visit before,value]
  | two p d op a b ia ib =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨word,tr⟩,label⟩,edge⟩,ha⟩,hb⟩ := ok
    obtain ⟨y,visit,path,eq⟩ := transfer sem edge tr arr
    have before := path.trans ((List.suffix_cons _ _).trans suf)
    cases h : double d (reg a) (reg b) op with
    | none => simp [h] at word
    | some w =>
      simp only [h,Option.any_some,beq_iff_eq] at word
      have live : vg d = true → active y = true := by
        intro vd
        exact MaskGate.enabled sem.masks wave (by simpa only [vd,Bool.not_true,Bool.false_or] using label) visit
      rw [reg,eq,sem.doubleStep _ _ _ _ _ _ _ visit h word live,ia ha visit before,ib hb visit before,value]

#print axioms eval

-- The second dQ arm is reached either directly or after a spill and
-- restore. There is no obligation to supply s6 at the join.
theorem restored (sem : Sem .dq c g half bits active f)
    (sep : CausalGrid.separated g 1 = true) (zero : g[0]? = some (.edge 1 1))
    (ok : restore c g = true) (arr : Arrive g 1976 ys) : f ys 6 = f [] 6 := by
  simp only [restore,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨reach,pre⟩,spill⟩,frame⟩,saved⟩,read⟩ := ok
  have entry := sem.frame 0 [] 6 (by decide) .start frame
  obtain ⟨p,more,y,defn,cut,stable⟩ :=
    CausalTail.Path.reaching (CausalGrid.source true) (CausalGrid.liveIn true)
      (CausalGrad.safe true) reach ys arr
  subst ys
  obtain ⟨path,eq⟩ := keep (r:=6) sem stable (by decide) arr
  have h : p = 0 ∨ p = 1875 := by simpa [CausalGrid.source] using defn
  rcases h with rfl|rfl
  · obtain rfl := first sep zero path
    exact eq.trans entry
  obtain ⟨z,wrote,_,val⟩ := transfer sem spill (by decide) path
  obtain ⟨u,orig,_,idx⟩ := transfer sem pre (by decide) wrote
  obtain rfl := first sep zero orig
  rw [eq,sem.singleStep _ _ 6 544 .load _ path (by rfl : single .dq 6 544 .load =
    some (CausalGrad.loadSlot 238 32 6)) read (by simp [vg]),
    val,sem.singleStep _ _ 544 6 .save _ wrote (by rfl : single .dq 544 6 .save =
    some (CausalGrad.saveSlot 238 32 6)) saved (by simp [vg]),idx,entry]
  rfl

def Inputs (c : Code) (g : Sync.Graph) (k : Kind) (x t : Nat) (xs : Hist)
    (active : Hist → Bool) :=
  ∃ bits f, Sem k c g (t%64/32) bits active f ∧
    (∀ r s, initial k r s = true → f [] r = datum x t s) ∧
    ∀ j y r s, Arrive g j y → (j::y) <:+ xs → boundary k j r s = true →
      s ≠ .block → f y r = datum x t s

def Validated (n : Nat) (c : Code) (l : Reconverge.Labels) (k : Kind) :=
  acceptsWith n c l k = true ∧ ∀ g, Sync.graph c = some g →
    ∀ i x t xs active, i < groups k → Inputs c g k x t xs active →
      MaskGate.Inputs c g k i (t%64) xs active (value x t (left k i)) (value x t (rowWith n k i))

theorem validate {n : Nat} (ok : acceptsWith n c l k = true) (wave : Reconverge.accepts c l = true) :
    Validated n c l k := by
  refine ⟨ok,?_⟩
  intro g hg i x t xs active hi h
  obtain ⟨bits,f,sem,init,shape⟩ := h
  simp only [acceptsWith,hg,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨sep,zero⟩,dq⟩,checks⟩ := ok
  have abi : ABI k g x t xs f := by
    refine ⟨init,?_⟩
    intro j y r s path suf bound
    by_cases isBlock : s = .block
    · subst s
      have h : k = .dq ∧ j = 1976 ∧ r = 6 := by
        cases k <;> simp [boundary] at bound ⊢ <;> exact bound
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact (restored sem sep zero (by simpa using dq) path).trans (init 6 .block (by decide))
    exact shape j y r s path suf bound isBlock
  have good := checks i hi
  simp only [checkWith,Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨⟨da,dv⟩,a⟩,v⟩ := good
  simp only [Reconverge.accepts,hg] at wave
  refine ⟨bits,f,(fun y r => f y (256+r)),sem.masks,?_⟩
  intro y path suf
  exact ⟨da ▸ eval sem abi wave sep zero _ a path suf,by simpa only [dv] using eval sem abi wave sep zero _ v path suf⟩

abbrev Certified := Validated 64
theorem certify (ok : accepts c l k = true) (wave : Reconverge.accepts c l = true) :
    Certified c l k := validate ok wave

#print axioms certify

def width : Kind → Nat
  | .out => 3
  | .dq => 1
  | .kv => 2

def origin (k : Kind) (i x : Nat) :=
  match k with
  | .out => CausalTail.startRow x
  | .dq => CausalGrid.origin true (2 ≤ i) x
  | .kv => CausalGrid.origin false (2 ≤ i) x

def bias (k : Kind) (i : Nat) := if k == .dq && i%2 == 1 then 64 else 0
def logical (k : Kind) (i x t : Nat) := origin k i x + bias k i + CausalTail.row t

theorem formula (hi : i < groups k) (hx : x < width k) (ht : t < 256) :
    (CausalTail.signed (value x t (rowWith 64 k i)) < CausalTail.signed (value x t (left k i))) ↔
    logical k i x t < 129 := by
  have leftOnly : value x t (left k i) = value x 0 (left k i) := by
    cases k <;> simp only [left] <;> (try split) <;> rfl
  have rightOnly : value x t (rowWith 64 k i) =
      (if k == .dq && i%2 == 1 then 64 ||| ((48 &&& (t >>> 2)) ||| (15 &&& t))
       else ((48 &&& (t >>> 2)) ||| (15 &&& t))) := by
    cases k <;> simp [rowWith] <;> (repeat' split) <;> rfl
  have leftAll : ∀ z : Kind, ∀ a : Fin (groups z), ∀ b : Fin (width z),
      value b.val 0 (left z a.val) = 129 - origin z a.val b.val ∧
      origin z a.val b.val < 129 := by
    intro z
    cases z <;> decide +kernel
  have rightAll : ∀ b : Bool, ∀ u : Fin 256,
      let r := (48 &&& (u.val >>> 2)) ||| (15 &&& u.val)
      (if b then 64 ||| r else r) = (if b then 64 else 0) + CausalTail.row u := by
    decide +kernel
  obtain ⟨eq,limit⟩ := leftAll k ⟨i,hi⟩ ⟨x,hx⟩
  have eq' : value x t (rowWith 64 k i) = bias k i + CausalTail.row t :=
    rightOnly.trans (rightAll _ ⟨t,ht⟩)
  have small : bias k i + CausalTail.row t < 2^31 := by
    unfold bias CausalTail.row
    split <;> omega
  have ok : 129 - origin k i x < 2^31 := by omega
  rw [leftOnly,eq,eq']
  simp only [CausalTail.signed,ite_eq_left small,ite_eq_left ok,logical]
  omega

def Exact (c : Code) (k : Kind) :=
  ∀ g, Sync.graph c = some g → ∀ i x t xs active,
    i < groups k → x < width k → t < 256 → Arrive g (gate k i) xs →
    Inputs c g k x t xs active →
    active xs = decide (logical k i x t < 129)

theorem exactMask (trees : Certified c l k) (masks : MaskGate.Certified c l k) :
    Exact c k := by
  intro g hg i x t xs active hi hx ht path inp
  have read := trees.2 g hg i x t xs active hi inp
  have cmp := (masks.2 g hg i (t%64) xs active _ _ hi (by omega) path read).2
  simpa only [formula hi hx ht] using cmp

#print axioms exactMask

-- Perturb a definition inside the live range, not the comparison,
-- its destination or the downstream EXEC transfer. Keep both graphs.
def middle (k : Kind) (i : Nat) :=
  match k with
  | .out => 289
  | .dq => [498,557,2411,2449][i]?.getD 0
  | .kv => if i < 2 then 749 else 2657

def controls (l : Reconverge.Labels) (k : Kind) (c : Code) (g : Sync.Graph) (i : Nat) :=
  let j := middle k i
  let s := site k i
  let set := fun r => c.setIfInBounds j (0x7e000280+2^17*r)
  (c[j]?.any fun u => decide (u < radix)) &&
    decide (Sync.graph (set s.v) = some g ∧ Sync.graph (set (s.v+1)) = some g) &&
    !check l k (set s.v) g i && check l k (set (s.v+1)) g i

def edits (c : Code) (l : Reconverge.Labels) (k : Kind) :=
  (Sync.graph c).any fun g => (List.range (groups k)).all (controls l k c g)

-- Same instruction width and graph, replace both 64-row increments
-- by zero. Audit the edited code under the very same ISA semantics.
def erased (c : Code) :=
  (c.setIfInBounds 542 0x280c0c80).setIfInBounds 2445 0x280c0c80

def delta (c : Code) (l : Reconverge.Labels) :=
  let d := erased c
  decide (Sync.graph d = Sync.graph c) && !accepts d l .dq &&
    acceptsWith 0 d l .dq && MaskGate.accepts d l .dq && Reconverge.accepts d l

def bit (n i t : Nat) :=
  decide (CausalTail.signed (value 0 t (rowWith n .dq i)) <
    CausalTail.signed (value 0 t (left .dq i)))

def changes (i : Nat) :=
  (List.range 256).filter fun t => bit 64 i t != bit 0 i t

theorem affected (hi : i < 4) (ht : t < 256) :
    bit 64 i t != bit 0 i t ↔ i = 3 ∧ t ∈ [0,16,32,48] := by
  have rows : ∀ u : Fin 256, ((48 &&& (u.val >>> 2)) ||| (15 &&& u.val)) = CausalTail.row u :=
    by decide +kernel
  have low : value 0 t (rowWith 0 .dq i) = CausalTail.row t := by
    simp [rowWith]
    (repeat' split) <;> simp [value,datum,unary,binary] <;> exact rows ⟨t,ht⟩
  have first := formula (k:=.dq) (i:=i) (x:=0) hi (by decide) ht
  have shift : value 0 t (left .dq i) = if i < 2 then 129 else 1 := by
    have aux : ∀ u : Fin 4, value 0 0 (left .dq u.val) = if u.val < 2 then 129 else 1 :=
      by decide +kernel
    refine Eq.trans ?_ (aux ⟨i,hi⟩)
    simp only [left]; split <;> rfl
  have small : CausalTail.row t < 2^31 := by unfold CausalTail.row; omega
  simp only [bit,first,low]
  rw [shift]
  have zero : CausalTail.row t < 1 ↔ t ∈ [0,16,32,48] := by
    have aux : ∀ u : Fin 256, CausalTail.row u < 1 ↔ u.val ∈ [0,16,32,48] := by decide +kernel
    exact aux ⟨t,ht⟩
  have lt : CausalTail.row t < 64 := by unfold CausalTail.row; omega
  simp [logical,bias,origin,CausalGrid.origin,CausalTail.signed,small,←zero]
  (repeat' split) <;> simp <;> omega

def Difference (c : Code) :=
  changes 0 = [] ∧ changes 1 = [] ∧ changes 2 = [] ∧ changes 3 = [0,16,32,48] ∧
  ∀ g, Sync.graph c = some g → ∀ i t xs, i < 4 → t < 256 → Arrive g (gate .dq i) xs →
    ∀ before after, Inputs c g .dq 0 t xs before → Inputs (erased c) g .dq 0 t xs after →
      (before xs != after xs ↔ i = 3 ∧ t ∈ [0,16,32,48]) ∧
      (before xs != after xs → before xs = false ∧ after xs = true ∧ logical .dq i 0 t = 192)

theorem difference (original : Exact c .dq) (ok : delta c l = true) : Difference c := by
  simp only [delta,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨graph,_⟩,new⟩,pass⟩,wave⟩ := ok
  have exactList (i : Nat) (hi : i < 4) :
      changes i = (List.range 256).filter (fun t => decide (i = 3 ∧ t ∈ [0,16,32,48])) := by
    apply List.filter_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact affected hi (List.mem_range.mp ht)
  refine ⟨by rw [exactList _ (by decide)]; decide +kernel,
    by rw [exactList _ (by decide)]; decide +kernel,
    by rw [exactList _ (by decide)]; decide +kernel,
    by rw [exactList _ (by decide)]; decide +kernel,?_⟩
  intro g hg i t xs hi ht visit before after a b
  have hg' := graph.trans hg
  have orig := original g hg i 0 t xs before hi (by decide) ht visit a
  have read := (validate new wave).2 g hg' i 0 t xs after hi b
  have change := ((MaskGate.certify pass wave).2 g hg' i (t%64) xs after _ _
    hi (by omega) visit read).2
  have normal : before xs = bit 64 i t := by
    simp only [bit,formula (k:=.dq) (i:=i) (x:=0) hi (by decide) ht,orig]
  have iff : before xs != after xs ↔ i = 3 ∧ t ∈ [0,16,32,48] := by
    rw [normal,change]
    exact affected hi ht
  refine ⟨iff,?_⟩
  intro wrong
  obtain ⟨rfl,mem⟩ := iff.mp wrong
  rw [orig,change]
  simp only [List.mem_cons,List.not_mem_nil] at mem
  rcases mem with rfl|rfl|rfl|rfl|bad <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩

#print axioms difference

end Hcu.Attention.MaskOperands
