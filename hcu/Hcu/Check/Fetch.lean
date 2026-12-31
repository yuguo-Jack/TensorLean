import Hcu.Check.Pipeline

/-!
Affine byte addresses for the dense A panels. Keep the base pointer
symbolic. High words carry the exact low-word addition that produced
their incoming carry, even when the compiler separates ADD and ADDC.
-/
namespace Hcu.Attention.Fetch

inductive Port | q | k | v | dout deriving DecidableEq, Repr

structure Linear where
  const : Nat := 0
  head : Nat := 0
  group : Nat := 0
  low : Nat := 0
  high : Nat := 0
  lane : Nat := 0
  deriving DecidableEq, Repr

def Linear.bound (a : Linear) :=
  a.const + a.head + a.group + 15*a.low + 48*a.high + 48*a.lane

def Linear.plus (a b : Linear) : Linear :=
  ⟨a.const+b.const,a.head+b.head,a.group+b.group,a.low+b.low,a.high+b.high,a.lane+b.lane⟩
def Linear.scale (a : Linear) (n : Nat) : Linear :=
  ⟨a.const*n,a.head*n,a.group*n,a.low*n,a.high*n,a.lane*n⟩

def Linear.eval (a : Linear) (h x t : Nat) :=
  a.const + a.head*h + a.group*x + a.low*(t%16) + a.high*(16*(t/64)) + a.lane*(16*(t/16%4))

theorem Linear.plus_eval (a b : Linear) (h x t : Nat) :
    (a.plus b).eval h x t = a.eval h x t + b.eval h x t := by
  simp only [eval,plus,Nat.add_mul]
  omega

theorem Linear.scale_eval (a : Linear) (n h x t : Nat) :
    (a.scale n).eval h x t = n * a.eval h x t := by
  simp only [eval,scale,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

inductive Word
  | lost | geOne | never | predHead | toggleHead
  | val (a : Linear)
  | lo (port : Port) (a : Linear)
  | hi (port : Port) (a : Linear)
  | carry (port : Port) (old next : Linear)
  deriving Inhabited, DecidableEq, Repr

def lit (n : Nat) : Word := .val {const := n}
def small (z : Linear) := if z.bound < 2^32 then Word.val z else .lost
def param (o : Nat) : Word :=
  match o with
  | 0 => .lo .q {}
  | 4 => .hi .q {}
  | 8 => .lo .k {}
  | 12 => .hi .k {}
  | 16 => .lo .v {}
  | 20 => .hi .v {}
  | 0x280 => .lo .dout {}
  | 0x284 => .hi .dout {}
  | 0x68 => lit 1
  | 0x30 | 0x38 | 0x40 | 0x2c0 => lit 128
  | 0x48 | 0x50 | 0x58 | 0x2c8 => lit 64
  | 0x34 | 0x3c | 0x44 | 0x4c | 0x54 | 0x5c | 0x2c4 | 0x2cc => lit 0
  | _ => .lost

def add (x y : Word) : Word × Word :=
  match x,y with
  | .lo p a,.val b | .val b,.lo p a =>
    let r := a.plus b
    if r.bound < 2^32 then (.lo p r,.carry p a r) else (.lost,.lost)
  | .val a,.val b =>
    let r := small (a.plus b)
    (r, if r = .lost then .lost else lit 0)
  | _,_ => (.lost,.lost)

def adc (x y c : Word) : Word :=
  match x,y,c with
  | .hi p a,.val b,.carry port prev next | .val b,.hi p a,.carry port prev next =>
    if p = port ∧ a = prev ∧ b = {} then .hi p next else .lost
  | .val a,.val b,.val t => small ((a.plus b).plus t)
  | _,_,_ => .lost

def mul (x y : Word) : Word :=
  if x = lit 0 ∨ y = lit 0 then lit 0 else
  match x,y with
  | .val a,.val b =>
    if a = {const := a.const} then small (b.scale a.const)
    else if b = {const := b.const} then small (a.scale b.const)
    else .lost
  | _,_ => .lost

structure Event where
  low : Word
  high : Word
  imm : Nat
  deriving DecidableEq, Repr

structure State where
  events : List Event := []
  file : Array Word := Array.replicate 512 .lost
  scc : Word := .lost
  vcc : Word := .lost

structure Context where
  known : Nat → Word
  pending : Nat → Option Nat
  tid : Nat → Bool
  mask : Nat

def step (s : State) (f : Context) (w y : Nat) : State := Id.run do
  let src := fun i =>
    if 128 ≤ i && i ≤ 192 then lit (i-128)
    else if i ≥ 128 && i < 256 then .lost
    else if f.known i != .lost then f.known i else s.file[i]?.getD .lost
  let mut a := s.file
  let mut sc := if f.mask.testBit 128 then .lost else s.scc
  let mut vc := if f.mask.testBit 106 || f.mask.testBit 107 then .lost else s.vcc
  if w == 0xbf8cc07f then
    for i in [:128] do
      if let some off := f.pending i then a := a.set! i (param off)
  if f.mask%2^128 != 0 then
    for i in [:128] do
      if f.mask.testBit i then a := a.set! i .lost
  if let some (dst,n) := Pipeline.destination w y then
    for i in [:n] do a := a.setIfInBounds (256+dst+i) .lost
  let hi := w/65536
  let d := hi%128
  let tag := hi-d
  let l := w%256
  let r := w/256%256
  let x := src l
  let z := src r
  if tag == 0xbe80 && r == 0 then a := a.set! d x
  let head : Word := .val {head := 1}
  -- For H=2, unsigned mul_hi(head, r) is zero for *every* 32-bit
  -- reciprocal estimate r. Only the integer correction needs a model.
  if tag == 0xbe80 && r == 48 && (x == head || x == lit 1) then a := a.set! d x
  if tag == 0x9600 && (x == head || z == head) then a := a.set! d (lit 0)
  if tag == 0x8180 then
    if z == lit 0 then a := a.set! d x
    if x == head && z == lit 1 then a := a.set! d .predHead
  if tag == 0x8800 && x == head then
    if z == lit 1 then a := a.set! d .toggleHead
    if z == lit 0 then a := a.set! d x
  if tag == 0x9000 && r == 159 && (x == head || x == .toggleHead) then
    a := a.set! d (lit 0)
  if hi == 0xbf09 && z == lit 1 then
    if x == head then sc := .geOne
    if x == lit 0 then sc := .never
  if tag == 0x8500 then
    if s.scc == .never then a := a.set! d z
    if s.scc == .geOne then
      if x == lit 1 && z == lit 0 then a := a.set! d head
      if x == .predHead && z == head then a := a.set! d (lit 0)
  if tag == 0x9200 || tag == 0x9600 then
    let t := mul x z
    if t != .lost then a := a.set! d (if tag == 0x9200 then t else lit 0)
  if tag == 0x8000 || tag == 0x8100 then
    let (v,c) := add x z
    a := a.set! d v
    if tag == 0x8000 then sc := c
  if tag == 0x8200 then a := a.set! d (adc x z s.scc)
  if tag == 0x8e80 && (r == 129 || r == 135) && src (l+1) == lit 0 then
    let t := mul x (lit (2^(r-128)))
    if t != .lost then a := (a.set! d t).setIfInBounds (d+1) (lit 0)
  if tag == 0x8f80 && r == 154 && src (l+1) == lit 0 then
    if let .val v := x then
      if v.bound < 2^26 then a := (a.set! d (lit 0)).setIfInBounds (d+1) (lit 0)
  let i := y%512
  let j := y/512%512
  let b := y/2^18%512
  if hi == 0xd1e8 && y < 2^27 && (b == 128 || (256 ≤ b && b < 511)) then
    let prod := mul (src i) (src j)
    let lo := (add prod (src b)).1
    a := a.set! (256+l) lo
    if lo != .lost then
      a := a.setIfInBounds (257+l) (if b == 128 then lit 0 else src (b+1))
  if w/256 == 0xd28f00 && i == 129 && 256 ≤ j && j < 511 && y < 2^18 then
    if src (j+1) = lit 0 then
      let t := mul (src j) (lit 2)
      if t != .lost then a := (a.set! (256+l) t).setIfInBounds (257+l) (lit 0)
  let op := w/2^25
  let dst := 256+w/2^17%256
  let u := src (w%512)
  let v := src (256+w/512%256)
  if op == 63 && w/512%256 == 1 then a := a.set! dst u
  if op == 19 && w%512 == 176 && f.tid (256+w/512%256) then a := a.set! dst (.val {lane := 1})
  if op == 25 then
    let (t,c) := add u v
    a := a.set! dst t
    vc := c
  if op == 28 then a := a.set! dst (adc u v s.vcc)
  return ⟨s.events,a,sc,vc⟩

def count (k : Nat) := if k == 0 then 2 else 8

def panelPort (k n : Nat) : Port :=
  if k == 1 then (if n < 4 then .k else .v)
  else if n < 4 then .q else .dout

def panel (k n : Nat) : Linear :=
  ⟨if k == 0 then 0 else 16384*(n/2%2),128,if k == 0 then 16384 else 0,256,256,1⟩

def expected (k n : Nat) : Event :=
  ⟨.lo (panelPort k n) (panel k n),.hi (panelPort k n) (panel k n),64*(n%2)⟩

def target (k : Nat) := (List.range (count k)).map (expected k)

def Complete (k : Nat) (s : State) := s.events = target k

instance (k s) : Decidable (Complete k s) := by unfold Complete; infer_instance

def accept (s : State) (k w y : Nat) : Option (State × Option Nat) := do
  if w/65536 != 0xdc5c || y/256%65536 != 0x7f00 then return (s,none)
  let n := s.events.length
  guard (n < count k && w/8192 == 0xdc5c8000/8192 && y%256 < 255)
  let e : Event := ⟨s.file[256+y%256]!,s.file[257+y%256]!,w%8192⟩
  guard (e = expected k n)
  return ({s with events := s.events ++ [e]},some n)

-- Decode a recorded address by pairing the pointer halves. An
-- unrelated high word never provides a semantic value.
def address (base : Port → Nat) (e : Event) (h x t : Nat) : Option Nat := do
  let .lo p a := e.low | none
  guard (e.high = .hi p a)
  return base p + a.eval h x t + e.imm

def row (k n x t : Nat) := 64*(if k == 0 then x else n/2%2) + 16*(t/64) + t%16
def col (n t : Nat) := 32*(n%2) + 8*(t/16%4)

theorem headEstimate (h r : Nat) (hh : h < 2) (hr : r < 2^32) : h*r/2^32 = 0 := by
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · simp
  · simpa using Nat.div_eq_of_lt hr

theorem physical {k s} (ok : Complete k s) (base : Port → Nat) (h x t n : Nat)
    (hh : h < 2) (hx : x < 2) (ht : t < 256) (hn : n < count k)
    (limit : base (panelPort k n) + 32768 ≤ 2^64) :
    let r := row k n x t
    let c := col n t
    let a := base (panelPort k n) + 256*r + 128*h + 2*c
    r < 128 ∧ c+8 ≤ 64 ∧ a+16 ≤ base (panelPort k n)+32768 ∧ a+16 ≤ 2^64 ∧
      s.events[n]?.bind (fun e => address base e h x t) = some a := by
  dsimp
  rw [ok]
  simp only [target,List.getElem?_map,List.getElem?_range hn,Option.map_some,
    Option.bind_some,address,expected,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,
    panel,Linear.eval,row,col]
  split <;> simp <;> omega

-- Each 8-element BF16 packet has one owner for a fixed operand.
-- The forward kernel selects the upper row tile by group, the two
-- backward kernels by the ordinal of the global read.
def owner (r c : Nat) := 64*(r%64/16) + 16*(c%32/8) + r%16
def groupId (k r : Nat) := if k == 0 then r/64 else 0
def ordinal (k matrix r c : Nat) :=
  4*matrix + (if k == 0 then 0 else 2*(r/64)) + c/32

theorem unique (k matrix r c : Nat) (hm : matrix < (if k == 0 then 1 else 2))
    (hr : r < 128) (hc : c < 64) :
    let t := owner r c
    let x := groupId k r
    let n := ordinal k matrix r c
    t < 256 ∧ x < 2 ∧ n < count k ∧ n/4 = matrix ∧
    row k n x t = r ∧ col n t + c%8 = c ∧
    ∀ t' x' n', t' < 256 → x' < 2 → (k ≠ 0 → x' = 0) → n' < count k →
      n'/4 = matrix → row k n' x' t' = r → col n' t' + c%8 = c →
      t' = t ∧ x' = x ∧ n' = n := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  case refine_7 =>
    intro t x n ht hx h0 hn hm' eqr eqc
    have hi : r/64 = (if k == 0 then x else n/2%2) := by
      unfold row at eqr
      omega
    have lo : c/32 = n%2 := by unfold col at eqc; omega
    have et : t = owner r c := by
      unfold row at eqr
      unfold col at eqc
      unfold owner
      omega
    refine ⟨et,?_,?_⟩
    · by_cases h : k = 0
      · simp [groupId,h,hi]
      · simp [groupId,h,h0 h]
    · unfold ordinal
      rw [hi,lo]
      by_cases h : k = 0 <;> simp [count,h] at hn ⊢ <;> omega
  all_goals
    by_cases h : k = 0 <;> simp [owner,groupId,ordinal,count,row,col,h] at * <;> omega

end Hcu.Attention.Fetch
