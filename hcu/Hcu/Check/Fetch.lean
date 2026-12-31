import Hcu.Check.Pipeline

/-!
Affine byte addresses for the dense direct panels, BUFFER streams and statistics. Keep the base pointer
symbolic. High words carry the exact low-word addition that produced
their incoming carry, even when the compiler separates ADD and ADDC.
-/
namespace Hcu.Attention.Fetch

inductive Port | q | k | v | dout | lse | delta deriving DecidableEq, Repr

structure Linear where
  const : Nat := 0
  head : Nat := 0
  group : Nat := 0
  low : Nat := 0
  high : Nat := 0
  lane : Nat := 0
  wave : Nat := 0
  octet : Nat := 0
  inner : Nat := 0
  deriving DecidableEq, Repr

def Linear.bound (a : Linear) :=
  a.const + a.head + a.group + 15*a.low + 48*a.high + 48*a.lane +
    3*a.wave + 15*a.octet + 7*a.inner

def Linear.plus (a b : Linear) : Linear :=
  ⟨a.const+b.const,a.head+b.head,a.group+b.group,a.low+b.low,a.high+b.high,a.lane+b.lane,
   a.wave+b.wave,a.octet+b.octet,a.inner+b.inner⟩
def Linear.scale (a : Linear) (n : Nat) : Linear :=
  ⟨a.const*n,a.head*n,a.group*n,a.low*n,a.high*n,a.lane*n,
   a.wave*n,a.octet*n,a.inner*n⟩

def Linear.eval (a : Linear) (h x t : Nat) :=
  a.const + a.head*h + a.group*x + a.low*(t%16) + a.high*(16*(t/64)) + a.lane*(16*(t/16%4)) +
    a.wave*(t/64) + a.octet*(t/8%16) + a.inner*(t%8)

theorem Linear.plus_eval (a b : Linear) (h x t : Nat) :
    (a.plus b).eval h x t = a.eval h x t + b.eval h x t := by
  simp only [eval,plus,Nat.add_mul]
  omega

theorem Linear.scale_eval (a : Linear) (n h x t : Nat) :
    (a.scale n).eval h x t = n * a.eval h x t := by
  simp only [eval,scale,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

inductive Word
  | scaledTid | halfWave | transOffset | descriptor (p : Port) (v : Linear)
  | lost | quad | geOne | never | predHead | toggleHead
  | val (a : Linear)
  | lo (port : Port) (a : Linear)
  | hi (port : Port) (a : Linear)
  | carry (port : Port) (old next : Linear)
  | minus (port : Port) (old next : Linear)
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
  | 0xa0 => .lo .lse {}
  | 0xa4 => .hi .lse {}
  | 0x318 => .lo .delta {}
  | 0x31c => .hi .delta {}
  | 0xb4 | 0xb8 => lit 128
  | 0x158 | 0x15c => lit 0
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

/-! BUFFER loads are grouped by the actual producer schedule. Packet
width is four BF16 values for the transposed path, eight for direct. -/
structure Packet where
  low : Word
  descriptor : Word
  limit : Word
  mode : Word
  scalar : Word
  vector : Word
  wide : Bool
  deriving DecidableEq, Repr

def transposed (k i : Nat) : Bool := if k == 2 then i%8 >= 4 else i%6 >= 2

def packetNo (k i : Nat) : Nat :=
  if k == 2 then (if i%8 >= 4 then i%8-4 else i%2)
  else if i%6 >= 2 then i%6-2 else i%6

def role (k i : Nat) : Port :=
  match k with
  | 0 => if transposed k i then .v else .k
  | 1 => if (i%12 < 6) == !(transposed k i) then .q else .dout
  | _ => if i%8 == 2 || i%8 == 3 then .v else .k

def half (k i : Nat) := 1 - i / Pipeline.length k

def planned (k i : Nat) : Packet :=
  let p := role k i
  let a : Linear := {const := 16384 * half k i, head := 128}
  let n := packetNo k i
  let tr := transposed k i
  let scalar := if tr then Word.transOffset else lit (64*n)
  let vector : Linear := if tr then {const := 4096*n,octet := 256,inner := 8}
                         else {low := 1024, lane := 1, wave := 256}
  ⟨.lo p a,.descriptor p a,lit 0x80000000,lit 0x20000,scalar,.val vector,!tr⟩

def packets (k : Nat) := (List.range (2*Pipeline.length k)).map (planned k)

structure State where
  packetsSeen : List Packet := []
  events : List Event := []
  stats : List Event := []
  file : Array Word := Array.replicate 512 .lost
  scc : Word := .lost
  vcc : Word := .lost

structure Context where
  known : Nat → Word
  pending : Nat → Option Nat
  tid : Nat → Bool
  quarter : Nat → Bool
  mask : Nat
  kind : Nat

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
      if let some off := f.pending i then
        let v := if off == 0xc4 then lit (if f.kind == 0 then 256 else 128) else param off
        a := a.set! i v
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
  if tag == 0xbe80 && r == 0 then
    a := a.set! d (if l == 255 then lit y else x)
  if tag == 0xbe80 && r == 1 && l < 127 then
    a := (a.set! d x).setIfInBounds (d+1) (src (l+1))
  if tag == 0xbe80 && r == 8 && l == 129 then a := a.set! d (lit 0x80000000)
  if tag == 0x8f00 && x == .val {wave := 64} then
    if r == 134 then a := a.set! d (.val {wave := 1})
    if r == 129 then a := a.set! d .halfWave
  if tag == 0x8600 && r == 255 && y == 0x7fffffc0 && x == .halfWave then
    a := a.set! d .transOffset
  if tag == 0x8e00 && r == 132 then a := a.set! d (mul x (lit 16))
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
  if hi == 0xbf13 && r == 128 && x == lit 0 && src (l+1) == lit 0 then sc := .never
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
  if tag == 0x8100 && r == 255 && y == 0x41000000 then
    if let .hi p v := x then a := a.set! d (.descriptor p v)
  if tag == 0x8200 then a := a.set! d (adc x z s.scc)
  if tag == 0x9000 && r == 159 then
    if let .val v := x then
      if v.bound < 2^31 then a := a.set! d (lit 0)
  if tag == 0x8f00 && r == 154 && x == lit 0 then a := a.set! d (lit 0)
  if tag == 0x8600 && r == 255 && y == 0xffffffc0 && x == lit 191 then a := a.set! d (lit 128)
  if tag == 0x8900 && r == 191 && x == lit 191 then a := a.set! d (lit 128)
  if tag == 0x8180 && r == 192 && x == lit 128 then a := a.set! d (lit 64)
  if tag == 0x8e00 && r == 134 && x == lit 128 then a := a.set! d (lit 8192)
  -- (0 - (8192 << 32)) >>ₛ 31 encodes the -16 KiB tile move.
  if tag == 0x8080 && x == lit 0 && z == lit 0 then
    a := a.set! d (lit 0)
    sc := lit 0
  if tag == 0x8280 && x == lit 0 && z == lit 8192 && s.scc == lit 0 then
    a := a.set! d (lit (2^32-8192))
  if tag == 0x9080 && r == 159 && x == lit 0 && src (l+1) == lit (2^32-8192) then
    a := (a.set! d (lit (2^32-16384))).setIfInBounds (d+1) (lit (2^32-1))
  if tag == 0x8000 && z == lit (2^32-16384) then
    if let .lo p v := x then
      if v.const ≥ 16384 then
        let t := {v with const := v.const-16384}
        a := a.set! d (.lo p t)
        sc := .minus p v t
  if tag == 0x8000 && r == 255 && y == 0xffffff00 then
    if let .lo p v := x then
      if v.const >= 256 then
        let t := {v with const := v.const-256}
        a := a.set! d (.lo p t)
        sc := .minus p v t
  if tag == 0x8200 && (r == 193 || z == lit (2^32-1)) then
    if let .minus p v t := s.scc then
      if x == .hi p v then a := a.set! d (.hi p t)
  if tag == 0x8e80 && (r == 129 || r == 130 || r == 135) && src (l+1) == lit 0 then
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
    if let .val _ := lo then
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
  if op == 19 && w%512 == 140 && f.quarter (256+w/512%256) then a := a.set! dst .quad
  if op == 18 && w%512 == 130 then
    a := a.set! dst (if v == .quad then .val {lane := 1} else mul (lit 4) v)
  if op == 18 && w%512 == 130 && f.tid (256+w/512%256) then a := a.set! dst .scaledTid
  if op == 19 && v == .scaledTid then
    if w%512 == 188 then a := a.set! dst (.val {low := 4})
    if w%512 == 156 then a := a.set! dst (.val {inner := 4})
  if op == 18 && w%512 == 129 then a := a.set! dst (mul v (lit 2))
  if op == 52 then a := a.set! dst (add u v).1
  if w/256 == 0xd28500 && y < 2^18 then a := a.set! (256+l) (mul (src i) (src j))
  if w/256 == 0xd1c800 && y/512 == 131+512*132 && f.tid i then
    a := a.set! (256+l) (.val {octet := 1})
  if w/256 == 0xd1fd00 && y < 2^27 && j == 129 then
    a := a.set! (256+l) (add (mul (src i) (lit 2)) (src b)).1
  if w/256 == 0xd1fe00 && y/2^18 == 129 then
    a := a.set! (256+l) (mul (add (src i) (src j)).1 (lit 2))
  if op == 25 then
    let (t,c) := add u v
    a := a.set! dst t
    vc := c
  if op == 28 then a := a.set! dst (adc u v s.vcc)
  return {s with file := a, scc := sc, vcc := vc}

def count (k : Nat) := if k == 0 then 2 else 8

def panelPort (k n : Nat) : Port :=
  if k == 1 then (if n < 4 then .k else .v)
  else if n < 4 then .q else .dout

def panel (k n : Nat) : Linear :=
  ⟨if k == 0 then 0 else 16384*(n/2%2),128,if k == 0 then 16384 else 0,256,256,1,0,0,0⟩

def expected (k n : Nat) : Event :=
  ⟨.lo (panelPort k n) (panel k n),.hi (panelPort k n) (panel k n),64*(n%2)⟩

def target (k : Nat) := (List.range (count k)).map (expected k)

def statCount (k : Nat) := if k == 1 then 16 else if k == 2 then 4 else 0

def isDelta (k n : Nat) : Bool :=
  if k == 1 then n/4%2 == 1 else n >= 2

def statPort (k n : Nat) := if isDelta k n then Port.delta else .lse

-- dK/dV process rows 64..127 first, then 0..63. Four x4 loads
-- per half, with lanes 0/16/32/48 taking adjacent four-row groups.
def statAddress (k n : Nat) : Linear :=
  if k == 1 then {const := 256*(1-n/8) + 64*(n%4), head := 512, lane := 1}
  else {const := 256*(n%2), head := 512, low := 4, high := 4}

def stat (k n : Nat) : Event :=
  ⟨.lo (statPort k n) (statAddress k n),.hi (statPort k n) (statAddress k n),0⟩

def statistics (k : Nat) := (List.range (statCount k)).map (stat k)

def bindPacket (s : State) (k w y : Nat) : Option State := do
  if w/65536 != 0xe05d && w/65536 != 0xe055 then return s
  let i := s.packetsSeen.length
  let d := y/65536%256*4
  let so := y/2^24
  guard (d+3 < 128 && so < 128 && i < 2*Pipeline.length k && y/256%256 == 0)
  guard (w == 0xe05d1000 || w == 0xe0551000)
  let a := s.file
  let packet : Packet := ⟨a[d]!,a[d+1]!,a[d+2]!,a[d+3]!,a[so]!,a[256+y%256]!,w == 0xe05d1000⟩
  guard (packet = planned k i)
  return {s with packetsSeen := s.packetsSeen ++ [packet]}

def observe (s : State) (k w y : Nat) : Option (State × Option Nat) := do
  if k == 0 || (w/65536 != 0xdc5c && w/65536 != 0xdc50) || y/65536%128 == 127 then
    return (s,none)
  let n := s.stats.length
  let i := y/65536%256
  guard (i < 127 && n < statCount k && y/256%256 == 0)
  guard (w/8192 == (if k == 1 then 0xdc5c8000 else 0xdc508000)/8192)
  let .lo p a := s.file[i]! | none
  guard (s.file[i+1]! = .hi p a)
  let .val b := s.file[256+y%256]! | none
  let v := a.plus b
  let off := w%8192
  let neg := if off >= 4096 then 8192 else 0
  guard (v.const + off >= neg)
  let eff := {v with const := v.const + off - neg}
  let e : Event := ⟨.lo p eff,.hi p eff,0⟩
  guard (e = stat k n)
  return ({s with stats := s.stats ++ [e]},some n)

def Complete (k : Nat) (s : State) := s.events = target k ∧ s.stats = statistics k ∧ s.packetsSeen = packets k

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

-- 0x41000000, the 2^31 descriptor bound and mode 0x20000 are
-- validated above. Linear resource addressing is an ISA premise.
def bufferAddress (base : Port → Nat) (p : Packet) (h t : Nat) : Option Nat := do
  let .lo port a := p.low | none
  guard (p.descriptor = .descriptor port a)
  let .val v := p.vector | none
  let off ← match p.scalar with
    | .val s => some (s.eval h 0 t)
    | .transOffset => some (64*(t/128))
    | _ => none
  return base port + a.eval h 0 t + off + v.eval h 0 t

def bufferRow (tr : Bool) (j t : Nat) :=
  if tr then 16*j+t/8%16 else 4*(t%16)+t/64
def bufferCol (tr : Bool) (j t : Nat) :=
  if tr then 32*(t/128)+4*(t%8) else 32*j+8*(t/16%4)
def width (tr : Bool) := if tr then 4 else 8
def slots (tr : Bool) := if tr then 4 else 2

theorem packetBound (k i : Nat) : packetNo k i < slots (transposed k i) := by
  unfold packetNo slots transposed
  by_cases h : k = 2
  · by_cases a : i%8 ≥ 4 <;> simp [h,a] <;> omega
  · by_cases a : i%6 ≥ 2 <;> simp [h,a] <;> omega

theorem bufferPhysical {k s} (ok : Complete k s) (base : Port → Nat) (h t i : Nat)
    (hh : h < 2) (ht : t < 256) (hi : i < 2*Pipeline.length k)
    (limit : base (role k i) + 32768 ≤ 2^64) :
    let tr := transposed k i
    let j := packetNo k i
    let r := 64*half k i + bufferRow tr j t
    let c := bufferCol tr j t
    let a := base (role k i) + 256*r + 128*h + 2*c
    r < 128 ∧ c+width tr ≤ 64 ∧ a+2*width tr ≤ base (role k i)+32768 ∧
      a+2*width tr ≤ 2^64 ∧ s.packetsSeen[i]?.bind (fun p => bufferAddress base p h t) = some a := by
  dsimp
  rw [ok.2.2]
  have b := packetBound k i
  have u : half k i ≤ 1 := Nat.sub_le _ _
  simp only [packets,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.bind_some]
  cases e : transposed k i <;>
    simp [bufferAddress,planned,lit,e,Linear.eval,bufferRow,bufferCol,width,slots,guard] at b ⊢ <;> omega

def ownerB (tr : Bool) (r c : Nat) :=
  if tr then 128*(c/32)+8*(r%16)+c%32/4 else 64*(r%4)+16*(c%32/8)+r/4
def slotB (tr : Bool) (r c : Nat) := if tr then r/16 else c/32

theorem allB (tr : Bool) (r c : Nat) (hr : r < 64) (hc : c < 64) :
    let t := ownerB tr r c
    let j := slotB tr r c
    t < 256 ∧ j < slots tr ∧ bufferRow tr j t = r ∧ bufferCol tr j t + c%width tr = c := by
  cases tr
  · have a : ownerB false r c / 64 = r%4 := by simp [ownerB]; omega
    have b : ownerB false r c / 16 = 4*(r%4)+c%32/8 := by simp [ownerB]; omega
    have d : ownerB false r c % 16 = r/4 := by simp [ownerB]; omega
    simp [slotB,bufferRow,bufferCol,width,slots,a,b,d]
    unfold ownerB
    simp
    omega
  · simp [ownerB,slotB,bufferRow,bufferCol,width,slots]; omega

theorem invertB (tr : Bool) (j t i : Nat) (hj : j < slots tr) (ht : t < 256) (hi : i < width tr) :
    let r := bufferRow tr j t
    let c := bufferCol tr j t+i
    ownerB tr r c = t ∧ slotB tr r c = j ∧ c%width tr = i := by
  have div : t/16/4 = t/64 := Nat.div_div_eq_div_mul t 16 4
  cases tr
  · simp [width, slots] at hj hi
    have a : (4*(t%16)+t/64)%4 = t/64 := by omega
    have b : (4*(t%16)+t/64)/4 = t%16 := by omega
    have c : (32*j+8*(t/16%4)+i)%32/8 = t/16%4 := by omega
    simp [ownerB,slotB,bufferRow,bufferCol,width,a,b,c]
    omega
  · simp [ownerB,slotB,bufferRow,bufferCol,width,slots] at hj hi ⊢
    omega

def statRow (k n t : Nat) :=
  if k == 1 then 64*(1-n/8) + 16*(n%4) + 4*(t/16%4)
  else 64*(n%2) + 16*(t/64) + t%16

theorem statPhysical {k s} (ok : Complete k s) (base : Port → Nat) (h t n : Nat)
    (hh : h < 2) (ht : t < 256) (hn : n < statCount k)
    (limit : base (statPort k n) + 1024 ≤ 2^64) :
    let r := statRow k n t
    let width := if k == 1 then 4 else 1
    let a := base (statPort k n) + 512*h + 4*r
    r+width ≤ 128 ∧ a+4*width ≤ base (statPort k n)+1024 ∧ a+4*width ≤ 2^64 ∧
      s.stats[n]?.bind (fun e => address base e h 0 t) = some a := by
  dsimp
  rw [ok.2.1]
  simp only [statistics,List.getElem?_map,List.getElem?_range hn,Option.map_some,
    Option.bind_some,address,stat,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,
    statRow,statAddress]
  split <;> simp [Linear.eval] <;> omega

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
  rw [ok.1]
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
