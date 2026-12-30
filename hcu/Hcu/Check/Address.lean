import Hcu.Check.Output

namespace Hcu.Attention.Address
open Output Raw

-- A register holds a 32-bit expression. Inputs name SGPRs or VGPRs
-- (256 + index) at the epilogue cut. Data arithmetic is killed. Only a
-- complete address expression with no unknown leaves can match a store.
inductive Op
  | add | carry | mul | mulHi | band | bor | shr | shl | shiftHi
  deriving BEq, DecidableEq, Repr
inductive Expr
  | unknown
  | reg (i : Nat)
  | lit (n : Nat)
  | bin (op : Op) (x y : Expr)
  deriving Inhabited, BEq, DecidableEq, Repr
open Expr

abbrev Pair := Expr × Expr
abbrev Env := Nat → Nat
def eval (e : Env) : Expr → Nat
  | .unknown => 0
  | .lit x => x
  | .reg x => e x
  | .bin op a b =>
    let x := eval e a
    let y := eval e b
    match op with
    | .add => (x+y)%radix
    | .carry => (x+y)/radix
    | .mul => x*y%radix
    | .mulHi => x*y/radix%radix
    | .band => x &&& y
    | .bor => x ||| y
    | .shr => x >>> y
    | .shl => (x <<< y)%radix
    | .shiftHi => (x/2147483648 + 2*y)%radix


def pair (i : Nat) : Pair := (.reg i,.reg (i+1))
def plus (x y : Pair) : Pair :=
  (.bin .add x.1 y.1, .bin .add (.bin .add x.2 y.2) (.bin .carry x.1 y.1))
def twice (x : Pair) : Pair :=
  (.bin .add x.1 x.1,.bin .shiftHi x.1 x.2)
def times (x y : Pair) : Pair :=
  (.bin .mul x.1 y.1, .bin .add
    (.bin .add (.bin .mulHi x.1 y.1) (.bin .mul x.1 y.2)) (.bin .mul x.2 y.1))

-- Scalar address calculation includes all batch/sequence offsets, even
-- the products whose dense, batch-zero values are expected to vanish.
def bump (a : Pair) (x y : Nat) := plus a (twice (times (pair x) (pair y)))
def start : Port → Pair
  | .out => bump (bump (plus (pair 48) (twice (pair 30))) 50 10) 2 18
  | .dk => bump (bump (bump (bump (pair 28) 48 8) 0 34) 0 58) 44 10
  | .dv => bump (bump (bump (bump (pair 30) 50 8) 2 34) 2 58) 46 10
  -- dQ pairs s30 with s35, and s34 with s31 (instructions 824 and 828).
  | .dq => plus (plus (bump (pair 2) 42 8) (twice (times (pair 10) (reg 30,reg 35))))
      (twice (times (pair 52) (reg 34,reg 31)))

def stride : Port → Pair
  | .out | .dv => pair 2
  | .dk => pair 0
  | .dq => pair 10

def vr (i : Nat) := reg (256+i)
def rowIndex (p : Port) (v : Nat) : Expr :=
  match p with
  | .out => vr 43
  | .dk | .dv =>
    let r := bin .bor (vr 133) (vr 132)
    if v < 2 then r else bin .bor (lit 64) r
  | .dq =>
    let top := bin .band (bin .shr (reg 72) (lit 2)) (lit 0x3ffffff0)
    let r := bin .bor top (vr 71)
    if v = 0 then r else bin .add (lit 64) r

def lane (p : Port) : Expr :=
  let src := match p with
    | .out => 44
    | .dk | .dv => 134
    | .dq => 67
  bin .shl (bin .band (lit 6) (vr src)) (lit 1)

def index (p : Port) (v : Nat) : Pair :=
  let a := stride p
  let b := rowIndex p v
  twice (bin .mul a.1 b, bin .add (bin .mul a.2 b) (bin .mulHi a.1 b))

def expected (p : Port) (v : Nat) :=
  let t := plus (start p) (index p v)
  (bin .add t.1 (lane p), bin .add (bin .add (lit 0) t.2) (bin .carry t.1 (lane p)))

structure State where
  file : Array Expr := (Array.range 512).map reg
  scc : Expr := unknown
  vcc : Expr := unknown
  deriving Inhabited

def src (s : State) (i : Nat) :=
  if 128 ≤ i && i ≤ 192 then lit (i-128) else if 128 ≤ i && i < 256 then unknown
  else s.file[i]?.getD unknown

def both (s : State) (i : Nat) : Pair := (src s i,src s (i+1))
def write (s : State) (i : Nat) (x : Expr) :=
  {s with file := s.file.setIfInBounds i x}
def put (s : State) (i : Nat) (x : Pair) := write (write s i x.1) (i+1) x.2

def advance (s : State) (w y : Nat) : Option State := do
  let sop := w/65536/128
  let d := w/65536%128
  let a := w%256
  let b := w/256%256
  let x := src s a
  let z := src s b
  if sop == 0x8000/128 then
    return {write s d (bin .add x z) with scc := bin .carry x z}
  if sop == 0x8200/128 then
    return {write s d (bin .add (bin .add x z) s.scc) with scc := unknown}
  if sop == 0x8100/128 then
    return {write s d (bin .add x z) with scc := unknown}
  if sop == 0x9200/128 then return write s d (bin .mul x z)
  if sop == 0x9600/128 then return write s d (bin .mulHi x z)
  if sop == 0x8e80/128 && b == 129 then
    return {put s d (twice (both s a)) with scc := unknown}
  if sop == 0x8f00/128 && b == 130 then
    return {write s d (bin .shr x z) with scc := unknown}
  if sop == 0x8600/128 && b == 255 then
    return {write s d (bin .band x (lit y)) with scc := unknown}
  if w/65536 == 0xbf8c then return s
  let i := y%512
  let j := y/512%512
  let k := y/262144%512
  if w/65536 == 0xd1e8 then
    guard (y < 2^27 && b < 104 && a < 255 && (k == 128 || (256 ≤ k && k < 511)))
    let lo := bin .mul (src s i) (src s j)
    let hi := bin .mulHi (src s i) (src s j)
    let prod := if k == 128 then (lo,hi) else plus (lo,hi) (both s k)
    return put (put s b (unknown,unknown)) (256+a) prod
  if w/256 == 0xd28f00 && i == 129 && 256 ≤ j && j < 511 && y < 2^18 then
    return put s (256+a) (twice (both s j))
  let op := w/2^25
  let dst := 256+w/2^17%256
  let u := src s (w%512)
  let v := src s (256+w/512%256)
  if op == 63 && w/512%256 == 1 then return write s dst u
  if op == 25 then return {write s dst (bin .add u v) with vcc := bin .carry u v}
  if op == 28 then
    return {write s dst (bin .add (bin .add u v) s.vcc) with vcc := unknown}
  if op == 19 then return write s dst (bin .band u v)
  if op == 20 && w%512 != 249 then return write s dst (bin .bor u v)
  if op == 18 then return write s dst (bin .shl v u)
  if op == 52 then return write s dst (bin .add u v)
  if op == 5 || (op == 63 && w/512%256 == 83) || (op == 20 && w%512 == 249) then
    return write s dst unknown
  none

structure Hit where
  pc : Nat
  addr : Nat
  terms : Pair
  deriving Inhabited, Repr

def span : Nat → Nat × Nat
  | 0 => (779,919)
  | 1 => (1071,1345)
  | 2 => (822,969)
  | _ => (0,0)

-- The optional LSE interval is skipped only in the forward function.
-- Its four live SGPRs and two VGPRs must be preserved on both edges.
def replay (c : Code) (kind : Nat) : Option (List Hit) := do
  let (first,last) := span kind
  guard (first < last && last ≤ c.size)
  let mut s : State := {}
  let mut hits := []
  for pc in [first:last] do
    if kind == 0 && 801 ≤ pc && pc < 877 then
      if pc == 801 then
        let mut t : State := { file := Array.replicate 512 unknown }
        for i in [2,3,9,11,299,300] do t := write t i (src s i)
        s := t
      continue
    let w := fst c pc
    let y := snd c pc
    if w/4096 == 0xdc708 && y/65536 == 0x7f then
      let a := y%256
      hits := ⟨pc,a,both s (256+a)⟩ :: hits
    else
      s ← advance s w y
  return hits.reverse

def port : Nat → Nat → Port
  | 0,_ => .out
  | 1,v => if v%2 = 0 then .dk else .dv
  | _,_ => .dq

def matchesAt (kind : Nat) (h : Hit) : Prop :=
  ∃ v, Placement.version kind h.pc h.addr = some v ∧ h.terms = expected (port kind v) v

def check (kind : Nat) (h : Hit) : Bool :=
  match Placement.version kind h.pc h.addr with
  | none => false
  | some v => decide (h.terms = expected (port kind v) v)

def accepts (c : Code) (kind : Nat) : Bool :=
  match replay c kind with
  | none => false
  | some hs => hs.length == 8 * Placement.versions kind && hs.all (check kind)

def Verified (c : Code) (kind : Nat) :=
  ∃ hs, replay c kind = some hs ∧ hs.length = 8 * Placement.versions kind ∧
    ∀ h ∈ hs, matchesAt kind h

theorem certify {c kind} (ok : accepts c kind = true) : Verified c kind := by
  unfold accepts at ok
  cases e : replay c kind with
  | none => simp [e] at ok
  | some hs =>
    simp only [e,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    refine ⟨hs,e,ok.1,?_⟩
    intro h mem
    have chk := ok.2 h mem
    unfold check at chk
    cases v : Placement.version kind h.pc h.addr with
    | none => simp [v] at chk
    | some i => exact ⟨i,v,by simpa [v] using chk⟩

-- Link register-expression equality to byte ownership. All premises here
-- describe inputs to the epilogue, never its result or the stored address.
def Holds (e : Env) (a : Pair) (n : Nat) :=
  eval e a.1 = n % radix ∧ eval e a.2 = n / radix
def Small (e : Env) (a : Pair) (n : Nat) :=
  eval e a.1 = n ∧ eval e a.2 = 0

theorem addSmall {e a b x y} (ha : Holds e a x) (hb : Small e b y)
    (bound : x+y < 2^64) : Holds e (plus a b) (x+y) := by
  unfold Holds plus
  simp only [eval,ha.1,ha.2,hb.1,hb.2,radix]
  constructor <;> omega

theorem addZero {e a b x} (ha : Holds e a x) (hb : Small e b 0)
    (bound : x < 2^64) : Holds e (plus a b) x :=
  addSmall ha hb bound

theorem zero {e a} (u : Pair) (ha : Small e a 0) :
    Small e (twice (times u a)) 0 := by
  simp [Small,twice,times,eval,ha.1,ha.2,radix]

theorem factor {e a b x y} (ha : Small e a x) (hb : Small e b y)
    (bound : x*y < 2^31) : Small e (twice (times a b)) (2*(x*y)) := by
  simp only [Small,twice,times,eval,ha.1,ha.2,hb.1,hb.2,radix,Nat.mul_zero,Nat.zero_mul]
  constructor <;> omega

def Live (e : Env) (base : Nat) (s : Site) : Port → Prop
  | .out => Holds e (pair 48) base ∧ Small e (pair 30) 0 ∧
      Small e (pair 50) 64 ∧ Small e (pair 10) s.head ∧
      Small e (pair 2) 128 ∧ Small e (pair 18) (64*s.x)
  | .dk => Holds e (pair 28) base ∧ Small e (pair 8) 0 ∧ Small e (pair 34) 0 ∧
      Small e (pair 58) 0 ∧ Small e (pair 44) 64 ∧ Small e (pair 10) s.head ∧
      Small e (pair 0) 128
  | .dv => Holds e (pair 30) base ∧ Small e (pair 8) 0 ∧ Small e (pair 34) 0 ∧
      Small e (pair 58) 0 ∧ Small e (pair 46) 64 ∧ Small e (pair 10) s.head ∧
      Small e (pair 2) 128
  | .dq => Holds e (pair 2) base ∧ Small e (pair 8) 0 ∧
      Small e (reg 30,reg 35) 0 ∧ Small e (pair 52) 64 ∧
      Small e (reg 34,reg 31) s.head ∧ Small e (pair 10) 128

theorem headBase {p e base s} (l : Legal p s) (mem : base + 32768 ≤ 2^64)
    (h : Live e base s p) :
    Holds e (start p) (base + 16384*s.x + 128*s.head) ∧ Small e (stride p) 128 := by
  have h0 : base < 2^64 := by omega
  have hh := l.2.1
  have hx := l.1
  cases p with
  | out =>
    obtain ⟨u,v,w,x,y,z⟩ := h
    have vz : Small e (twice (pair 30)) 0 := by simp [twice,Small,eval,v.1,v.2]
    change s.x < 2 ∧ _ at hx
    have k := addSmall (addZero u vz h0) (factor w x (by omega)) (by omega)
    have n := addSmall k (factor y z (by omega)) (by omega)
    rw [show base + 2*(64*s.head) + 2*(128*(64*s.x)) =
      base + 16384*s.x + 128*s.head by omega] at n
    exact ⟨n,y⟩
  | dk | dv =>
    obtain ⟨u,v,w,x,y,z,a⟩ := h
    have sx : s.x = 0 := hx.1
    rw [sx,show base + 16384*0 + 128*s.head = base + 2*(64*s.head) by omega]
    refine ⟨?_,a⟩
    exact addSmall (addZero (addZero (addZero u (zero _ v) h0)
      (zero _ w) h0) (zero _ x) h0) (factor y z (by omega)) (by omega)
  | dq =>
    obtain ⟨u,v,w,x,y,a⟩ := h
    have sx : s.x = 0 := hx.1
    rw [sx,show base + 16384*0 + 128*s.head = base + 2*(64*s.head) by omega]
    refine ⟨?_,a⟩
    exact addSmall (addZero (addZero u (zero _ v) h0)
      (zero _ w) h0) (factor x y (by omega)) (by omega)

def Threads (e : Env) (t : Nat) : Port → Prop
  | .out => e 299 = Placement.row false t ∧ e 300 = t >>> 3
  | .dk | .dv => e 389 = (t >>> 2) &&& 48 ∧ e 388 = t &&& 15 ∧ e 390 = t >>> 3
  | .dq => e 72 = t / 64 * 64 ∧ e 327 = t &&& 15 ∧ e 323 = t >>> 3

theorem vectorInputs {p s e} (l : Legal p s) (h : Threads e s.tid p) :
    eval e (rowIndex p s.ver) = localRow p s ∧ eval e (lane p) = Placement.laneByte s.tid := by
  have small : ∀ t : Fin 256, ((6 &&& (t.val >>> 3)) <<< 1)%radix = Placement.laneByte t := by
    decide +kernel
  have eq := small ⟨_,l.2.2.1⟩
  simp only at eq
  cases p with
  | out =>
    obtain ⟨r,t⟩ := h
    simp only [rowIndex,lane,localRow,vr,eval]
    rw [show e (256+44) = _ from t, eq]
    exact ⟨r,rfl⟩
  | dk | dv =>
    obtain ⟨a,b,c⟩ := h
    simp only [rowIndex,lane,localRow,vr,eval]
    rw [show e (256+134) = _ from c, eq]
    constructor
    · split <;> simp only [eval,show e (256+133) = _ from a,show e (256+132) = _ from b] <;> rfl
    · rfl
  | dq =>
    obtain ⟨a,b,c⟩ := h
    simp only [rowIndex,lane,localRow,vr,eval]
    rw [show e (256+67) = _ from c, eq]
    constructor
    · split <;> simp only [eval,a,show e (256+71) = _ from b] <;> rfl
    · rfl

theorem physical {p s base e} (l : Legal p s) (mem : base + 32768 ≤ 2^64)
    (h : Live e base s p) (th : Threads e s.tid p) :
    Holds e (expected p s.ver) (vgpr p base s) := by
  obtain ⟨startOK,st⟩ := headBase l mem h
  obtain ⟨r,b⟩ := vectorInputs l th
  have sum := local_spec l
  have lr := (bounds l).2.2.1
  have hh := l.2.1
  obtain ⟨_,c⟩ := Placement.layout (p == .dq) ⟨s.tid,l.2.2.1⟩
  simp only at c
  have idx : Small e (index p s.ver) (256*localRow p s) := by
    simp only [index,Small,twice,eval,st.1,st.2,r,radix,Nat.zero_mul]
    constructor <;> omega
  have a := addSmall startOK idx (by omega)
  rw [vgpr_spec l mem]
  let u := plus (start p) (index p s.ver)
  change Holds e u _ at a
  have small : base + 16384*s.x + 128*s.head + 256*localRow p s +
      Placement.laneByte s.tid < 2^64 := by omega
  unfold Holds expected
  change eval e (bin .add u.1 (lane p)) = _ ∧
    eval e (bin .add (bin .add (lit 0) u.2) (bin .carry u.1 (lane p))) = _
  simp only [eval,b,a.1,a.2,radix]
  constructor <;> omega

def Physical (h : Hit) (k : Nat) :=
  ∀ v, Placement.version k h.pc h.addr = some v →
  ∀ e base s, s.ver = v → Legal (port k v) s → base + 32768 ≤ 2^64 →
  Live e base s (port k v) → Threads e s.tid (port k v) →
  Holds e h.terms (vgpr (port k v) base s)

def Bound (c : Code) (k : Nat) :=
  ∃ hs, replay c k = some hs ∧ hs.length = 8 * Placement.versions k ∧
    ∀ h ∈ hs, matchesAt k h ∧ Physical h k

theorem bound {c k} (ok : accepts c k = true) : Bound c k := by
  obtain ⟨hs,r,len,each⟩ := certify ok
  refine ⟨hs,r,len,?_⟩
  intro h m
  refine ⟨each h m,?_⟩
  obtain ⟨v,vv,terms⟩ := each h m
  intro w ww e base s ver l mem live th
  rw [vv] at ww
  cases ww
  rw [terms]
  have ph := physical l mem live th
  rw [ver] at ph
  exact ph

end Hcu.Attention.Address
