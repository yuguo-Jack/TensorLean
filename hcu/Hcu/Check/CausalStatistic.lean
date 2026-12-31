import Hcu.Check.OutputGrid
import Hcu.Check.LSE

namespace Hcu.Attention.CausalStatistic
open Raw CausalPath WidePack
open WaveMachine (lseBit lseOpen)
open MaskOperands (left row)

-- PC 1612 performs a new comparison, reusing the same row and
-- remaining-length operands as the earlier BF16 store mask.
def mask (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) :=
  MaskOperands.valid l .out c g 1612 (left .out 0) &&
  MaskOperands.valid l .out c g 1612 (row .out 0) &&
  MaskOperands.valid l .out c g 1613 (.one 1611 257 .high (.entry 256 .thread)) &&
  MaskGate.full l 1612 && MaskGate.full l 1613 &&
  c[1612]? == some (CausalGrad.cmp 2 37 66) &&
  c[1613]? == some 0x7d940280 && c[1614]? == some 0x868a026a &&
  c[1615]? == some 0xbe82200a && c[1616]? == some 0xbf880016 &&
  decide (g[1616]? = some (.edge 1617 1636)) &&
  c[1635]? == some (two 0xdc708000 0x7f4801) && c[1636]? == some 0x87fe027e

def check (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) :=
  mask c g l && CausalPath.check c g .out 1 false && CausalPath.check c g .out 1 true

variable {c : Code} {g : Sync.Graph} {l : Reconverge.Labels} {x w t i j : Nat} {xs : List Nat}

theorem visits (ok : check c g l = true) (tr : Walk g .out x w i xs) (done : g[i]? = some .halt) :
    xs.count 1635 = (active .out 0 x w).toNat := by
  simp only [check,Bool.and_eq_true] at ok
  have test : CausalPath.check c g .out 1 (active .out 1 x w) = true := by
    cases active .out 1 x w
    · exact ok.1.2
    · exact ok.2
  obtain ⟨live,_,cnt⟩ := CausalPath.invariant test (.inr ⟨rfl,rfl⟩) tr
  have last : 1636 ≤ i := of_decide_eq_true (localRule test done live).2
  rw [cnt 1635 (by decide) (by decide)]
  have after : 1635 < i := last
  change seen (active .out 0 x w) 1635 i = _
  cases active .out 0 x w <;> simp [seen,after]

-- Check the incoming and outgoing edges around the entire address
-- block. No trace or predecessor list is assumed from the extractor.
def region := CausalChoice.statTrace ++ List.range' 1611 25
def prefixOf (p : Nat) : Option (List Nat) :=
  if p < 1558 || 1635 < p then some []
  else if region.contains p then some ((region.filter (· < p)).reverse)
  else none

def consistent (i j : Nat) :=
  !nonempty .out i j || match prefixOf i with
  | none => true
  | some hist => (prefixOf j).any fun next => next.isEmpty || next == i::hist

def edges (g : Sync.Graph) :=
  (List.range g.size).all fun i => Exec.Targets (consistent i) g[i]!

theorem history (ok : edges g = true) (tr : Walk g .out x w i xs) :
    ∃ pre, prefixOf i = some pre ∧ ∃ y, xs = pre ++ y := by
  induction tr with
  | start => exact ⟨[],rfl,[],rfl⟩
  | @next i j n xs prior node step perm ih =>
    obtain ⟨pre,atI,y,rfl⟩ := ih
    simp only [edges,List.all_eq_true,List.mem_range] at ok
    obtain ⟨hi,eq⟩ := getElem?_eq_some_iff.mp node
    have all := ok i hi
    rw [getElem!_pos g i hi,eq] at all
    have good : consistent i j = true := by
      cases n with
      | halt => contradiction
      | barrier a =>
        change j = a at step
        subst j
        exact all
      | edge a b =>
        change j = a ∨ j = b at step
        rcases step with rfl | rfl
        · exact (Bool.and_eq_true _ _ |>.mp all).1
        · exact (Bool.and_eq_true _ _ |>.mp all).2
    have live := ((Bool.and_eq_true _ _ |>.mp perm).1 |> (Bool.and_eq_true _ _).mp).1
    cases e : prefixOf j with
    | none => simp [consistent,live,atI,e] at good
    | some u =>
      refine ⟨u,rfl,?_⟩
      have h : u = [] ∨ u = i::pre := by simpa [consistent,live,atI,e] using good
      rcases h with rfl|rfl
      · exact ⟨_,rfl⟩
      · exact ⟨y,rfl⟩

def pcs := (CausalChoice.statTrace ++ List.range' 1611 24).reverse

theorem past (ok : edges g = true) (tr : Walk g .out x w 1635 xs) :
    ∃ y, xs = pcs ++ y := by
  obtain ⟨pre,eq,tail⟩ := history ok tr
  have val : prefixOf 1635 = some pcs := by decide +kernel
  obtain rfl := Option.some.inj (eq.symm.trans val)
  exact tail

open Address Address.Expr
def times4 (p : Pair) := twice (twice p)
def signHigh (e : Expr) := bin .mul (bin .shr e (lit 31)) (lit (radix-1))
def scale (e : Expr) := times4 (e,signHigh e)

-- Fixed-width operations that are absent from the BF16 epilogue.
-- An arithmetic right shift by 31 sign-extends a scalar or vector.
def step (s : State) (w y : Nat) : Option State := do
  let d := w/65536%128
  let a := w%256
  if w/128/65536 == 0x8e80/128 && w/256%256 == 130 then
    return {put s d (times4 (both s a)) with scc := unknown}
  if w/128/65536 == 0x9000/128 && w/256%256 == 159 then
    return {write s d (signHigh (src s a)) with scc := unknown}
  let l := y%512
  let r := y/512%512
  if w/256 == 0xd28500 && y < 2^18 then
    return write s (256+a) (bin .mul (src s l) (src s r))
  if w/256 == 0xd28f00 && l == 130 && 256 ≤ r && r < 511 && y < 2^18 then
    return put s (256+a) (times4 (both s r))
  if w/2^25 == 17 && w%512 == 159 then
    return write s (256+w/2^17%256) (signHigh (src s (256+w/512%256)))
  advance s w y

def head := bin .add (bin .mul (reg 45) (reg 6))
  (bin .mul (bin .mul (reg 45) (reg 57)) (reg 34))
def expect : Pair :=
  let offset := times4 (lit 0, lit 0)
  let h := plus (plus (pair 52) offset) (scale head)
  let tile := plus h (scale (bin .mul (lit 1) (reg 35)))
  plus tile (scale (bin .mul (lit 1) (reg 322)))

-- The mask slice checks s66 = layout, the two bit selects and
-- s[4:5] = 0 when the layout word is zero. Only ABI, workgroup,
-- tile and row operands survive the cut. All other reads are unknown.
def replay (c : Code) : Option Pair := do
  guard (CausalChoice.statOperands.all fun p => c[p.1]? == some p.2)
  guard (c[1580]? == some 0xbe8d0081 && c[1581]? == some 0xbe8f002d)
  let mut s : State := {file := Array.replicate 512 unknown}
  for a in [6,34,35,45,52,53,57,322] do s := write s a (reg a)
  s := put s 4 (lit 0,lit 0)
  s ← step s (fst c 1578) (snd c 1578)
  s := write (write s 13 (lit 1)) 15 (src s 45)
  for p in [1593,1594,1595] ++ List.range' 1617 18 do
    s ← step s (fst c p) (snd c p)
  return both s 257

def args (e : Env) (base h z t : Nat) :=
  Holds e (pair 52) base ∧ e 45 = 129 ∧ e 34 = 0 ∧ e 6 = h ∧
    e 35 = CausalTail.startRow z ∧ e 322 = CausalTail.row t

theorem small (e : Env) (f : Expr) {n : Nat} (eq : Address.eval e f = n) (hn : n < 256) :
    Small e (scale f) (4*n) := by
  have hi : n >>> 31 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  simp only [Small,scale,times4,twice,signHigh,Address.eval,eq,hi,Nat.zero_mul,radix]
  constructor <;> omega

theorem address {e base h z t} (abi : args e base h z t) (hh : h < 2)
    (live : CausalTail.logical z t < 129)
    (mem : base+1032 ≤ 2^64) :
    Holds e expect (base + 4*(129*h + CausalTail.logical z t)) := by
  obtain ⟨ptr,len,batch,hd,tile,localRow⟩ := abi
  have headEq : Address.eval e head = 129*h := by
    simp only [head,Address.eval,len,batch,hd,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,radix]
    omega
  have zero : Small e (times4 (lit 0,lit 0)) 0 := by simp [Small,times4,twice,Address.eval]
  unfold CausalTail.logical at live ⊢
  have r : Address.eval e (bin .mul (lit 1) (reg 322)) = CausalTail.row t := by
    simp only [Address.eval,localRow,Nat.one_mul,radix]; omega
  have b : Address.eval e (bin .mul (lit 1) (reg 35)) = CausalTail.startRow z := by
    simp only [Address.eval,tile,Nat.one_mul,radix]; omega
  have u := addSmall ptr zero (by omega)
  have a := addSmall u (small e _ headEq (by omega)) (by omega)
  have d := addSmall a (small e _ b (by omega)) (by omega)
  have k := addSmall d (small e _ r (by omega)) (by omega)
  rw [show base + 4*(129*h + (CausalTail.startRow z + CausalTail.row t)) =
    base+0 + 4*(129*h) + 4*CausalTail.startRow z + 4*CausalTail.row t by omega]
  exact k

-- The two final cndmask sites are on correlated SCC branches. A plain
-- backwards scan would admit the path that skips both definitions.
def mode := Accumulator.View.norm 1429 1498 1537
def demand (i : Nat) (flag : Bool) :=
  if flag then i == 1498 || i == 1499 else i == 1497 || (1537 ≤ i && i ≤ 1635)
def produces (i : Nat) := i == 1496 || i == 1536
def frame (c : Code) (i : Nat) := CausalTail.protectedReg c i 328
def pass (c : Code) (i j : Nat) :=
  [false,true].all fun flag =>
    !demand j flag || !Accumulator.allowed mode i j flag || produces i ||
      (frame c i && demand i (Accumulator.mark mode i j flag))
def available (c : Code) (g : Sync.Graph) :=
  (List.range g.size).all fun i => Exec.Targets (pass c i) g[i]!

def source (c : Code) (xs : List Nat) :=
  ∃ p newer y, produces p = true ∧ xs = newer ++ p::y ∧ ∀ i ∈ newer, frame c i = true

theorem origin (ok : available c g = true) {flag}
    (p : Accumulator.Path g mode flag j xs) (need : demand j flag = true) :
    source c xs := by
  induction xs generalizing j flag with
  | nil =>
    have emptyTrace := p.1
    cases emptyTrace
    cases flag <;> contradiction
  | cons i xs ih =>
    obtain ⟨legal,pre⟩ := Accumulator.previous p
    have arr := p.1
    cases arr with
    | @next _ _ n _ _ node edge =>
      simp only [available,List.all_eq_true,List.mem_range] at ok
      obtain ⟨hi,eq⟩ := getElem?_eq_some_iff.mp node
      have deps := ok i hi
      rw [getElem!_pos g i hi,eq] at deps
      have test : pass c i j = true := by
        cases n with
        | halt => contradiction
        | barrier a => change j = a at edge; subst j; exact deps
        | edge a b =>
          change j = a ∨ j = b at edge
          rcases edge with rfl | rfl
          · exact (Bool.and_eq_true _ _ |>.mp deps).1
          · exact (Bool.and_eq_true _ _ |>.mp deps).2
      have rule := List.all_eq_true.mp test flag (by cases flag <;> simp)
      cases prod : produces i with
      | true => exact ⟨i,[],xs,prod,rfl,by simp⟩
      | false =>
        simp only [need,legal,prod,Bool.not_true,Bool.false_or,Bool.and_eq_true] at rule
        obtain ⟨pc,more,y,hp,hist,kept⟩ := ih pre rule.2
        exact ⟨pc,i::more,y,hp,by rw [hist];rfl,by simpa only [List.forall_mem_cons] using And.intro rule.1 kept⟩

def enabled (x t : Nat) := t%64 < 16 ∧ CausalTail.logical x t < 129
theorem live (hx : x < 3) (ht : t < 256) : lseBit x t = true ↔ enabled x t := by
  have eq := MaskOperands.formula (k:=.out) (i:=0) (x:=x) (t:=t) (by decide) hx ht
  have eq' : MaskOperands.logical .out 0 x t = CausalTail.logical x t := by rfl
  simp only [lseBit,WaveMachine.bit,MaskOperands.row,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,eq,eq',LSE.mask t ht,enabled,and_comm]

def owner (i : Nat) := 64*(i%64/16) + i%16
def block (i : Nat) := 2-i/64
def target (base h i : Nat) := base+4*(129*h+i)

theorem writer (hi : i < 129) :
    block i < 3 ∧ owner i < 256 ∧ lseBit (block i) (owner i) = true ∧
    CausalTail.logical (block i) (owner i) = i ∧ active .out 0 (block i) (owner i/64) = true := by
  have hx : block i < 3 := by unfold block; omega
  have ht : owner i < 256 := by unfold owner; omega
  rw [live hx ht]
  simp only [enabled,active,baseRow,beq_self_eq_true,↓reduceIte,decide_eq_true_eq,
    CausalTail.logical,CausalTail.startRow,CausalTail.tile,CausalTail.row,block,owner]
  repeat' constructor <;> omega

theorem only (hx : x < 3) (ht : t < 256) (written : lseBit x t = true) :
    CausalTail.logical x t < 129 ∧ block (CausalTail.logical x t) = x ∧
    owner (CausalTail.logical x t) = t := by
  rw [live hx ht] at written
  simp only [enabled,CausalTail.logical,CausalTail.startRow,CausalTail.tile,CausalTail.row,block,owner] at *
  repeat' constructor <;> omega

theorem apart {base h h' x' t'} (hx : x < 3) (ht : t < 256) (w : lseBit x t = true)
    (hx' : x' < 3) (ht' : t' < 256) (w' : lseBit x' t' = true)
    (same : target base h (CausalTail.logical x t) = target base h' (CausalTail.logical x' t')) :
    h = h' ∧ x = x' ∧ t = t' := by
  obtain ⟨hr,b,r⟩ := only hx ht w
  obtain ⟨hr',b',r'⟩ := only hx' ht' w'
  unfold target at same
  have eq : CausalTail.logical x t = CausalTail.logical x' t' := by omega
  rw [eq] at b r
  exact ⟨by omega,b.symm.trans b',r.symm.trans r'⟩

def deps : List CausalTail.Dep :=
  [(0,1558,34),(0,1558,6),(13,1558,45),(12,1558,52),(12,1558,53),
   (190,1558,35),(237,1558,322),(24,1561,67),(3,1558,66),(3,24,66),
   (237,1617,322),(190,1623,35),(12,1619,52),(12,1620,53),
   (13,1578,45),(13,1581,45)]

def locked (c : Code) (g : Sync.Graph) :=
  c[0]? == some 0xbea20007 && c[12]? == some (two 0xc0060d02 0xa0) &&
  c[13]? == some (two 0xc00a0b02 0xb0) && c[190]? == some 0x8e238638 &&
  c[1566]? == some 0x868e7e2e && c[1567]? == some 0x850d4440 &&
  c[1568]? == some 0x900e9f0d && c[1599]? == some 0xbf82000b &&
  c[1496]? == some (two 0xd1000048 0xa9348) &&
  c[1536]? == some (two 0xd1000048 0xa2b44) &&
  (CausalChoice.statTrace.all fun i =>
    (1593 ≤ i || CausalTail.protectedReg c i 34) && (1594 ≤ i || CausalTail.protectedReg c i 6)) &&
  deps.all (CausalTail.valid c g)

def accepts (c : Code) (l : Reconverge.Labels) :=
  (Sync.graph c).any fun g =>
    check c g l && edges g && locked c g && decide (replay c = some expect) &&
    available c g && StoreValue.gate c g l 1429 1498 1537

def sourceValue (g : Sync.Graph) (c : Code) (xs : List Nat) :=
  ∃ p newer y, produces p = true ∧ xs = newer ++ p::y ∧
    (∀ i ∈ newer, frame c i = true) ∧
    ∀ half bits on f, MaskOperands.Sem .out c g half bits on f →
      f xs 328 = f (p::y) 328

theorem compute (ok : available c g = true) (arr : Arrive g 1635 xs)
    (guarded : StoreValue.gate c g l 1429 1498 1537 = true)
    (wave : Reconverge.ok c g l = true)
    (flags : StoreValue.Flags c g (1635::xs)) : sourceValue g c xs := by
  have full : ∀ i, Reconverge.label l i = .full → CausalSource.Needs g i c := by
    intro i eq s reach
    have inv := Reconverge.invariant wave reach
    rw [eq] at inv
    exact inv
  have tr : Accumulator.Path g mode false 1635 xs :=
    ⟨arr,StoreValue.noSkip guarded full arr flags,by simp [Accumulator.Clear]⟩
  obtain ⟨p,newer,y,prod,rfl,stable⟩ := origin ok tr (by decide)
  exact ⟨p,newer,y,prod,rfl,stable,fun _ _ _ _ sem =>
    (MaskOperands.keep (r:=328) sem stable (by decide) arr).2⟩

def readyGate (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) :=
  CausalGrid.separated g 1 && decide (g[0]? = some (.edge 1 1)) &&
    MaskGate.full l 1614 && MaskGate.full l 1615 && mask c g l

-- Values in the projected file immediately before both compare
-- instructions. The input premises concern single-instruction
-- semantics, IDs and shape, never the result of the branch.
def laneFrom (f : MaskOperands.File) (y : List Nat) :=
  decide (CausalTail.signed (f y 322) < CausalTail.signed (f y 37)) &&
    (f (1612::y) 257 == 0)

def Gates (c : Code) (g : Sync.Graph) :=
  ∀ x t xs, t < 256 → Arrive g 1616 xs →
    ∃ y, xs = 1615::1614::1613::1612::y ∧
    ∀ bits on f, MaskOperands.Sem .out c g (t%64/32) bits on f →
      MaskOperands.ABI .out g x t xs f → laneFrom f y = lseBit x t

theorem gates (ok : readyGate c g l = true) (wave : Reconverge.ok c g l = true)
    (linear : WidePack.linearIn g 1612 1616 = true) : Gates c g := by
  intro x t xs ht arr
  simp only [readyGate,mask,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨sep,zero⟩,_⟩,_⟩,argsOK⟩ := ok
  have win := StoreValue.window (mode:=.ordinary) linear (x:=xs) ⟨arr,True.intro⟩
  have before := win.1 1612 (by decide) (by decide)
  have eq : xs = 1615::1614::1613::1612::StoreValue.history 1616 xs 1612 := by
    have a := win.2 1612 (by decide) (by decide)
    have b := win.2 1613 (by decide) (by decide)
    have d := win.2 1614 (by decide) (by decide)
    have e := win.2 1615 (by decide) (by decide)
    rw [show 1615+1 = 1616 by decide] at e
    rw [show 1614+1 = 1615 by decide] at d
    rw [show 1613+1 = 1614 by decide] at b
    rw [show 1612+1 = 1613 by decide] at a
    rw [d,b,a] at e
    simpa [StoreValue.history] using e
  let y := StoreValue.history 1616 xs 1612
  refine ⟨y,eq,?_⟩
  intro bits on f sem abi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := argsOK
  have path : Arrive g 1613 (1612::y) := by
    have next := (win.1 1613 (by decide) (by decide)).1
    rwa [win.2 1612 (by decide) (by decide)] at next
  have u : (1612::y) <:+ xs := ⟨[1615,1614,1613],eq.symm⟩
  have v : (1613::1612::y) <:+ xs := ⟨[1615,1614],eq.symm⟩
  have leftVal := MaskOperands.eval sem abi wave sep zero _ a before.1 u
  have rightVal := MaskOperands.eval sem abi wave sep zero _ b before.1 u
  have test := MaskOperands.eval sem abi wave sep zero _ d path v
  change f y 37 = _ at leftVal
  change f y 322 = _ at rightVal
  change f (1612::y) 257 = (48 &&& t) at test
  unfold laneFrom
  rw [leftVal,rightVal,test,Nat.and_comm 48 t]
  rfl

-- The projected store reads v72 from the prefix immediately before
-- its dynamic visit. Reuse the logs and values of the BF16 grid.
noncomputable def image (logs : OutputGrid.Logs) (v : OutputGrid.Values) (base p : Nat) :
    Option (BitVec 32) := do
  let z := p-base
  guard (base ≤ p && z < 1032 && z%4 == 0)
  let h := z/516
  let r := z/4%129
  let t := owner r
  let x := block r
  let (_,pre) ← FinalCell.latest (· = 1635) (OutputGrid.scheduled logs h x t).hist
  return v h x (t/64) (t%64) pre 72 2

theorem lookup {logs base h r pre} (hh : h < 2) (hr : r < 129)
    (which : FinalCell.latest (· = 1635)
      (OutputGrid.scheduled logs h (block r) (owner r)).hist = some (1635,pre)) (v : OutputGrid.Values) :
    image logs v base (target base h r) =
      some (v h (block r) (owner r/64) (owner r%64) pre 72 2) := by
  have hi : base ≤ target base h r := by unfold target; omega
  have offset : target base h r - base = 4*(129*h+r) := by unfold target; omega
  have valid : 4*(129*h+r) < 1032 := by omega
  have even : 4*(129*h+r)%4 = 0 := by omega
  have head : 4*(129*h+r)/516 = h := by omega
  simp [image,hi,offset,valid,even,head,Nat.mod_eq_of_lt hr,which,guard]

def Contract (c : Code) (l : Reconverge.Labels) :=
  ∃ g, Sync.graph c = some g ∧ OutputGrid.Ready c g .out ∧ Gates c g ∧
    check c g l = true ∧ locked c g = true ∧ replay c = some expect ∧
    (∀ d ∈ deps, CausalTail.Reaching c g d) ∧
    (∀ x t, x < 3 → t < 256 → (lseBit x t = true ↔ enabled x t)) ∧
    (∀ x w pc xs, Walk g .out x w pc xs → g[pc]? = some .halt →
      xs.count 1635 = (active .out 0 x w).toNat) ∧
    ∀ logs, OutputGrid.Complete c g .out logs → ∀ base h i, h < 2 → i < 129 →
    base+1032 ≤ 2^64 →
      let z := block i
      let t := owner i
      let state := OutputGrid.scheduled logs h z t
      lseBit z t = true ∧ target base h i + 4 ≤ base+1032 ∧
      (∀ e, args e base h z t → Holds e expect (target base h i)) ∧
      (∀ h' x' t', x' < 3 → t' < 256 → lseBit x' t' = true →
        target base h' (CausalTail.logical x' t') = target base h i → h' = h ∧ x' = z ∧ t' = t) ∧
      state.hist.count 1635 = 1 ∧
      ∃ pre, (∃ y, pre = pcs ++ y) ∧
        FinalCell.latest (· = 1635) state.hist = some (1635,pre) ∧
        (∀ v, image logs v base (target base h i) = some (v h z (t/64) (t%64) pre 72 2)) ∧
        Arrive g 1635 pre ∧
        (StoreValue.Flags c g (state.pc::state.hist) → sourceValue g c pre)

def validate (c : Code) (l : Reconverge.Labels) :=
  accepts c l && (Sync.graph c).any fun g => readyGate c g l && linearIn g 1612 1616

theorem certify {bs} (ok : validate c l = true) (exec : Reconverge.accepts c l = true)
    (work : WaveMachine.Certified c .out bs) : Contract c l := by
  obtain ⟨g,hg,_⟩ := id work
  have ready := OutputGrid.ready work hg
  simp only [validate,accepts,hg,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨checkOK,edgesOK⟩,fixed⟩,decoded⟩,avail⟩,guarded⟩,inputs,straight⟩ := ok
  simp only [Reconverge.accepts,hg] at exec
  refine ⟨g,hg,ready,gates inputs exec straight,checkOK,fixed,decoded,?_,
    fun _ _ => live,fun _ _ _ _ => visits checkOK,?_⟩
  · intro d hd
    exact CausalTail.reaching (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp fixed).2 d hd)
  intro logs run base h i hh hi mem z t state
  obtain ⟨hz,ht,on,eq,go⟩ := writer hi
  obtain ⟨tr,done⟩ := ready.2 logs run h z t hh hz ht
  have once := visits checkOK (CausalK.base tr) done
  rw [go] at once
  change state.hist.count 1635 = 1 at once
  refine ⟨on,by unfold target; omega,?_,?_,once,?_⟩
  · intro e abi
    have reach : CausalTail.logical z t < 129 := eq.symm ▸ hi
    have result := address abi hh reach mem
    change CausalTail.logical z t = i at eq
    rw [eq] at result
    exact result
  · intro h' z' t' hz' ht' on' dst
    exact apart (base:=base) (h:=h') (h':=h) hz' ht' on' hz ht on (by rw [eq]; exact dst)
  have memPC : 1635 ∈ state.hist := List.count_pos_iff.mp (by omega)
  obtain ⟨gap,pre,cut⟩ := List.append_of_mem memPC
  obtain ⟨_,step⟩ := StoreCell.past tr cut
  have which : FinalCell.latest (· = 1635) state.hist = some (1635,pre) := by
    rw [cut] at once ⊢
    apply FinalCell.select (hit:=(· = 1635)) rfl
    rintro j mem rfl
    have := List.count_pos_iff.mpr mem
    simp only [List.count_append,List.count_cons_self] at once
    omega
  refine ⟨pre,past edgesOK (CausalK.base step),which,lookup hh hi which,arrive (CausalK.base step),?_⟩
  intro flags
  exact compute avail (arrive (CausalK.base step)) guarded exec
    (StoreCell.flagsBefore (gap:=state.pc::gap) flags (by rw [cut];rfl))

#print axioms certify

-- Re-decode the inline AND operand rather than assuming it stayed 48.
-- Replacing 48 with 32 preserves every wave decision but doubles the
-- number of writers of each live row. This edit is never dispatched.
def patch (c : Code) := c.setIfInBounds 1611 0x260200a0
def affected (c : Code) (x t : Nat) : Bool :=
  let w := fst c 1611
  let src := w%512
  w/512 == 0x26020000/512 && 128 ≤ src && src ≤ 192 &&
    WaveMachine.bit .out 0 x t && (t &&& (src-128)) == 0

def rejected (c : Code) (l : Reconverge.Labels) :=
  let bad := patch c
  decide (Sync.graph bad = Sync.graph c) && !validate bad l &&
  decide (replay bad = some expect) &&
  c[1611]? == some 0x260200b0 && bad[1611]? == some 0x260200a0 &&
  ([1612,1613,1614,1615,1616,1635,1636].all fun i => bad[i]? == c[i]?) &&
  ([1611,1612,1613,1614,1615,1616,1635,1636].all fun i =>
    !validate (c.setIfInBounds i 0xbf800000) l) &&
  ((List.range' 1617 18).all fun i => !(replay (c.setIfInBounds i 0xbf800000) == some expect)) &&
  !(replay (c.setIfInBounds 1634 0x38040502) == some expect)

def Fault (c : Code) (l : Reconverge.Labels) :=
  let bad := patch c
  Sync.graph bad = Sync.graph c ∧ validate bad l = false ∧ replay bad = some expect ∧
  (∀ x, x < 3 → ∀ w : WaveMachine.Wave,
    ((List.range 64).any fun r => affected bad x (64*w.val+r)) = lseOpen x w) ∧
  ∀ base h i, h < 2 → i < 129 → base+1032 ≤ 2^64 →
    let z := block i
    let t := owner i
    t+16 < 256 ∧ t/64 = (t+16)/64 ∧
    affected c z t = true ∧ affected c z (t+16) = false ∧
    affected bad z t = true ∧ affected bad z (t+16) = true ∧
    ∀ e e', args e base h z t → args e' base h z (t+16) →
      Holds e expect (target base h i) ∧ Holds e' expect (target base h i)

def doubleBit (x t : Nat) := WaveMachine.bit .out 0 x t && (t &&& 32) == 0

set_option maxHeartbeats 1800000 in
theorem fault (edits : rejected c l = true) : Fault c l := by
  simp only [rejected,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at edits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨graph,reject⟩,same⟩,old⟩,new⟩,_⟩,_⟩,_⟩,_⟩ := edits
  have orig (x t) : affected c x t = lseBit x t := by
    unfold affected fst
    simp only [old]
    rfl
  have edit (x t) : affected (patch c) x t = doubleBit x t := by
    unfold affected fst
    simp only [new]
    rfl
  unfold Fault
  simp only [orig,edit]
  refine ⟨graph,reject,same,?_,?_⟩
  · intro x hx w
    suffices ∀ b : Fin 3, ∀ u : WaveMachine.Wave,
        ((List.range 64).any fun r => doubleBit b (64*u.val+r)) = lseOpen b u from
      this ⟨_,hx⟩ w
    decide +kernel
  intro base h i hh hi mem
  obtain ⟨hz,ht,on,eq,_⟩ := writer hi
  have controls : ∀ j : Fin 129, let x := block j; let r := owner j
      r+16 < 256 ∧ r/64 = (r+16)/64 ∧
      lseBit x (r+16) = false ∧ doubleBit x r = true ∧ doubleBit x (r+16) = true ∧
      CausalTail.logical x (r+16) = j := by decide +kernel
  obtain ⟨lt,wave,off,one,two,alt⟩ := controls ⟨_,hi⟩
  refine ⟨lt,wave,on,off,one,two,?_⟩
  intro e e' a b
  change CausalTail.logical (block i) (owner i+16) = i at alt
  exact ⟨by simpa only [eq,target] using address a hh (eq.symm ▸ hi) mem,
    by simpa only [alt,target] using address b hh (alt.symm ▸ hi) mem⟩

#print axioms fault

end Hcu.Attention.CausalStatistic
