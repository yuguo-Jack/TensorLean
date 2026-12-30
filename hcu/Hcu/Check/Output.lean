import Hcu.Check.Placement

namespace Hcu.Attention.Output
open Placement Dense

-- The 32-bit ADD_CO/ADDC_CO pair. In particular an arbitrary allocation
-- can straddle a 4 GiB boundary. Do not identify VCC with a constant zero.
def addPair (a b : Nat) :=
  let low := a % 2^32 + b % 2^32
  low % 2^32 + 2^32 * ((a / 2^32 + b / 2^32 + low / 2^32) % 2^32)

theorem addPair_spec (a b : Nat) (h : a + b < 2^64) : addPair a b = a + b := by
  unfold addPair
  dsimp
  have small : a / 2^32 + b / 2^32 + (a % 2^32 + b % 2^32) / 2^32 < 2^32 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

-- Two MAD_U64_U32, keeping the low word of the second, then LSHLREV_B64.
def strideBytes (stride r : Nat) :=
  let m := (stride % 2^32 * r) % 2^64
  let hi := (stride / 2^32 * r + m / 2^32) % 2^32
  ((m % 2^32 + 2^32 * hi) * 2) % 2^64

theorem stride_spec (r : Nat) (h : r < 128) : strideBytes 128 r = 256*r := by
  unfold strideBytes
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.zero_mul, Nat.zero_add]
  omega

-- Active grid for the observed [128,2,64] BF16 dispatch. The second
-- dK/dV CTA along x has an empty event list, proved separately by Dense.
inductive Port | out | dk | dv | dq deriving DecidableEq, Repr

def kind : Port → Nat
  | .out => 0
  | .dk | .dv => 1
  | .dq => 2

structure Site where
  x : Nat
  head : Nat
  ver : Nat
  tid : Nat
  j : Nat
  b : Nat
  deriving DecidableEq, Repr

def active (p : Port) (x v : Nat) : Prop :=
  match p with
  | .out => x < 2 ∧ v = 0
  | .dk => x = 0 ∧ (v = 0 ∨ v = 2)
  | .dv => x = 0 ∧ (v = 1 ∨ v = 3)
  | .dq => x = 0 ∧ v < 2

def Legal (p : Port) (s : Site) :=
  active p s.x s.ver ∧ s.head < 2 ∧ s.tid < 256 ∧ s.j < 8 ∧ s.b < 2

def tile (p : Port) (s : Site) :=
  match p with
  | .out => s.x
  | .dk | .dv => s.ver/2
  | .dq => s.ver

def canonical (p : Port) (r h c : Nat) : Site :=
  let v := match p with
    | .out => 0
    | .dk => 2*(r/64)
    | .dv => 2*(r/64)+1
    | .dq => r/64
  ⟨if p = .out then r/64 else 0, h, v, owner (r%64) c, c/8, c%2⟩

def time (p : Port) (s : Site) := 64*tile p s + row (p == .dq) s.tid
def col (s : Site) := laneByte s.tid/2 + 8*s.j + s.b

theorem bounds {p s} (l : Legal p s) :
    tile p s < 2 ∧ s.ver < versions (kind p) ∧ time p s < 128 ∧ col s < 64 := by
  obtain ⟨a,h,t,j,b⟩ := l
  obtain ⟨r,c⟩ := layout (p == .dq) ⟨s.tid,t⟩
  simp only at r c
  have aux : tile p s < 2 ∧ s.ver < versions (kind p) := by
    cases p <;> simp [active,kind,tile,versions] at a ⊢ <;> omega
  unfold time col
  omega

theorem covers (p : Port) {r h c : Nat} (hr : r < 128) (hh : h < 2) (hc : c < 64) :
    let s := canonical p r h c
    Legal p s ∧ time p s = r ∧ s.head = h ∧ col s = c := by
  obtain ⟨ht,hj,hb,eq,ec⟩ := hits (p == .dq) (r%64) c (by omega) hc
  have ta : active p (canonical p r h c).x (canonical p r h c).ver ∧
      tile p (canonical p r h c) = r/64 := by
    cases p <;> simp [active,canonical,tile] <;> omega
  dsimp only
  refine ⟨⟨ta.1,hh,ht,hj,hb⟩,?_,rfl,?_⟩
  · unfold time
    rw [ta.2]
    simp only [canonical,eq]
    omega
  · simp only [canonical,col]
    omega

theorem inverse {p s} (l : Legal p s) :
    canonical p (time p s) s.head (col s) = s := by
  obtain ⟨a,_,t,j,b⟩ := l
  obtain ⟨r,c⟩ := layout (p == .dq) ⟨s.tid,t⟩
  simp only at r c
  have atSlot : Hits (p == .dq) (time p s % 64) (col s) s.tid s.j s.b := by
    unfold Hits time col
    omega
  obtain ⟨ht,hj,hb⟩ := unique atSlot
  have tt : time p s / 64 = tile p s := by unfold time; omega
  simp only [canonical,tt,← ht,← hj,← hb]
  cases s
  cases p <;> simp [active,tile] at a ⊢ <;> omega

def localRow (p : Port) (s : Site) :=
  let r := row (p == .dq) s.tid
  match p with
  | .out => r
  | .dk | .dv => if s.ver < 2 then r else 64 ||| r
  | .dq => if s.ver = 0 then r else (64 + r) % 2^32

theorem local_spec {p s} (l : Legal p s) :
    localRow p s + 64*s.x = time p s := by
  obtain ⟨a,_,t,_⟩ := l
  have le : row (p == .dq) s.tid < 64 := by
    obtain ⟨r,_⟩ := layout (p == .dq) ⟨s.tid,t⟩
    simp only at r
    omega
  have step : ∀ i : Fin 64, 64 ||| i.val = 64+i.val := by decide +kernel
  have eq := step ⟨_,le⟩
  simp only at eq
  unfold time localRow
  simp only [eq]
  cases p <;> simp [active,tile] at a le ⊢ <;> first | omega | (split <;> omega)

def lin (r h c : Nat) := 256*r + 128*h + 2*c

-- The SGPR pair is interpreted as the start of the head on forward
-- CTA x, or as the start of the head on the two backward kernels.
def sgpr (base : Nat) (s : Site) := addPair base (16384*s.x + 128*s.head)
def vgpr (p : Port) (base : Nat) (s : Site) :=
  addPair (addPair (sgpr base s) (strideBytes 128 (localRow p s))) (laneByte s.tid)
def addr (p : Port) (base : Nat) (s : Site) (imm : Nat) :=
  (vgpr p base s + imm + 2*s.b) % 2^64

theorem vgpr_spec {p s base} (l : Legal p s) (ok : base + 32768 ≤ 2^64) :
    vgpr p base s = base + 256*time p s + 128*s.head + laneByte s.tid := by
  have t := (bounds l).2.2.1
  have e := local_spec l
  have h := l.2.1
  obtain ⟨_,c⟩ := layout (p == .dq) ⟨s.tid,l.2.2.1⟩
  simp only at c
  unfold vgpr sgpr
  rw [stride_spec _ (by omega), addPair_spec base _ (by omega),
    addPair_spec (base + _) _ (by omega), addPair_spec _ _ (by omega)]
  omega

theorem exact {p s base} (l : Legal p s) (ok : base + 32768 ≤ 2^64) :
    addr p base s (16*s.j) = base + lin (time p s) s.head (col s) ∧
    lin (time p s) s.head (col s) + 2 ≤ 32768 := by
  obtain ⟨_,_,t,x⟩ := bounds l
  have h := l.2.1
  obtain ⟨_,c⟩ := layout (p == .dq) ⟨s.tid,l.2.2.1⟩
  simp only at c
  unfold addr lin col
  unfold col at x
  rw [vgpr_spec l ok,Nat.mod_eq_of_lt (by omega)]
  omega

-- Inverse on bytes, including the high byte within each stored BF16.
-- Separation is requested only for distinct backing tensors.
def Regions (base : Port → Nat) :=
  (∀ p, base p + 32768 ≤ 2^64) ∧
  ∀ p q, p ≠ q → base p + 32768 ≤ base q ∨ base q + 32768 ≤ base p

theorem disjoint {base : Port → Nat} (ok : Regions base)
    {p q s t a b} (l : Legal p s) (r : Legal q t) (ha : a < 2) (hb : b < 2)
    (eq : addr p (base p) s (16*s.j) + a = addr q (base q) t (16*t.j) + b) :
    p = q ∧ s = t ∧ a = b := by
  obtain ⟨e1,w1⟩ := exact l (ok.1 p)
  obtain ⟨e2,w2⟩ := exact r (ok.1 q)
  rw [e1,e2] at eq
  have same : p = q := by
    by_cases ne : p = q
    · exact ne
    have := ok.2 p q ne
    omega
  subst q
  have hs := l.2.1
  have ht := r.2.1
  have cs := (bounds l).2.2.2
  have ct := (bounds r).2.2.2
  unfold lin at eq
  have er : time p s = time p t := by omega
  have eh : s.head = t.head := by omega
  have ec : col s = col t := by omega
  refine ⟨rfl,?_,by omega⟩
  have inv := inverse l
  rw [er,eh,ec,inverse r] at inv
  exact inv.symm

-- All active workgroups of one tensor must supply the projected store
-- offsets, even when choices at erased branches differ per wave.
def Issued (prog : Program) (p : Port) (fuel : Nat) :=
  ∀ s, Legal p s → ∀ choices, ∃ tr stores,
    run prog choices fuel (initial s.x) = some (tr,stores) ∧
    (offsets prog (kind p) s.ver stores)[s.j]? = some (16*s.j)

theorem issue {prog p fuel} (h : ∀ x v, active p x v → ∃ tr allowed,
    GroupTotal prog x fuel tr allowed ∧ Placement.ready prog (kind p) allowed = true) :
    Issued prog p fuel := by
  intro s l choices
  obtain ⟨tr,allowed,total,ok⟩ := h s.x s.ver l.1
  obtain ⟨stores,mem,done⟩ := total.1 choices
  simp only [Placement.ready,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  refine ⟨tr,stores,done,?_⟩
  rw [ok.2 _ mem s.ver (bounds l).2.1]
  have all : ∀ j : Fin 8, [0,16,32,48,64,80,96,112][j.val]? = some (16*j.val) := by
    decide +kernel
  exact all ⟨s.j,l.2.2.2.1⟩

def program (f kv q : Program) : Port → Program
  | .out => f
  | .dk | .dv => kv
  | .dq => q

abbrev Choices := Port → Nat → Nat → Nat → Nat → Bool

def Landed (f kv q : Program) (fuel : Nat) (base : Port → Nat)
    (choices : Choices) (p : Port) (s : Site) (byte target : Nat) :=
  let prog := program f kv q p
  Legal p s ∧ byte < 2 ∧ ∃ tr stores imm,
    run prog (choices p s.x s.head (s.tid/64)) fuel (initial s.x) = some (tr,stores) ∧
    (offsets prog (kind p) s.ver stores)[s.j]? = some imm ∧
    addr p (base p) s imm + byte = target

def Complete (f kv q : Program) (fuel : Nat) :=
  ∀ base, Regions base → ∀ choices p r h c byte,
    r < 128 → h < 2 → c < 64 → byte < 2 →
    let target := base p + lin r h c + byte
    let hit := fun port s b => Landed f kv q fuel base choices port s b target
    hit p (canonical p r h c) byte ∧
    ∀ port s b, hit port s b → port = p ∧ s = canonical p r h c ∧ b = byte

theorem complete {f kv q fuel} (all : ∀ p, Issued (program f kv q p) p fuel) :
    Complete f kv q fuel := by
  intro base ok choices p r h c byte hr hh hc hb
  obtain ⟨l,e1,e2,e3⟩ := covers p hr hh hc
  let s := canonical p r h c
  obtain ⟨tr,stores,done,got⟩ := all p s l (choices p s.x s.head (s.tid/64))
  have a := (exact l (ok.1 p)).1
  rw [e1,e2,e3] at a
  refine ⟨⟨l,hb,tr,stores,16*s.j,done,got,congrArg (· + byte) a⟩,?_⟩
  intro port t b hit
  obtain ⟨lt,bt,tr',stores',imm,run',read',where'⟩ := hit
  obtain ⟨tr'',stores'',done',got'⟩ := all port t lt (choices port t.x t.head (t.tid/64))
  rw [run'] at done'
  cases done'
  rw [got'] at read'
  cases read'
  exact disjoint ok lt l bt hb (where'.trans (congrArg (· + byte) a.symm))

theorem certify {f kv q fuel tf tk tq af ak aq}
    (f0 : check f tf af fuel (initial 0) = true ∧ Placement.ready f 0 af = true)
    (f1 : check f tf af fuel (initial 1) = true ∧ Placement.ready f 0 af = true)
    (k0 : check kv tk ak fuel (initial 0) = true ∧ Placement.ready kv 1 ak = true)
    (q0 : check q tq aq fuel (initial 0) = true ∧ Placement.ready q 2 aq = true) :
    Complete f kv q fuel := by
  apply complete
  intro p
  apply issue
  intro x v h
  cases p with
  | out =>
    have hx : x = 0 ∨ x = 1 := by simp [active] at h; omega
    rcases hx with hx | hx <;> subst x
    · exact ⟨_,_,groupTotal f0.1,f0.2⟩
    · exact ⟨_,_,groupTotal f1.1,f1.2⟩
  | dk | dv =>
    have hx : x = 0 := h.1
    subst x
    exact ⟨_,_,groupTotal k0.1,k0.2⟩
  | dq =>
    have hx : x = 0 := h.1
    subst x
    exact ⟨_,_,groupTotal q0.1,q0.2⟩

end Hcu.Attention.Output
