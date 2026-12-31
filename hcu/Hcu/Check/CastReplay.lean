import Hcu.Check.Interior

namespace Hcu.Contiguous.CastReplay
open Hcu.Attention.Raw

-- Per live lane. The only scalar pair in this slice is the predicate
-- s[98:99]. BFE and LSHR here use nonzero immediate widths/shifts.
inductive Op
  | mov (d k : Nat)
  | unordered (a b : Nat)
  | bfe (d a shift width : Nat)
  | add3 (d a b c : Nat)
  | choose (d f t : Nat)
  | shr (d a shift : Nat)
  deriving DecidableEq, Repr

def decode (row : Nat) : Option Op := do
  let x := row%radix
  if row < radix then
    guard (x/2^25 == 0x10 && 128 ≤ x%512 && x%512 < 160)
    return .shr (x/2^17%256) (x/512%256) (x%512-128)
  let y := row/radix-1
  guard (y < radix)
  if x%2^17 == 0x2ff && x/2^25 == 0x3f then
    return .mov (x/2^17%256) y
  let d := x%256
  let a := y%512
  let b := y/512%512
  let c := y/2^18%512
  guard (y < 2^27 && a ≥ 256)
  if x == 0xd0480062 && b ≥ 256 && c == 0 then
    return .unordered (a-256) (b-256)
  if x/256 == 0xd1c800 && 128 ≤ b && b < 160 && 128 < c && c < 160 then
    return .bfe d (a-256) (b-128) (c-128)
  guard (b ≥ 256)
  if x/256 == 0xd1ff00 && c ≥ 256 then
    return .add3 d (a-256) (b-256) (c-256)
  guard (x/256 == 0xd10000 && c == 98)
  return .choose d (a-256) (b-256)

structure Lane where
  v : Nat → Nat
  pred : Bool

def put (s : Lane) (d x : Nat) : Lane := {s with v := fun r => if r = d then x else s.v r}
def nan (w : Nat) := w/8388608%256 == 255 && w%8388608 != 0

def step (s : Lane) : Op → Lane
  | .mov d k => put s d k
  | .unordered a b => {s with pred := nan (s.v a) || nan (s.v b)}
  | .bfe d a i n => put s d (s.v a / 2^i % 2^n)
  | .add3 d a b c => put s d ((s.v a + s.v b + s.v c)%radix)
  | .choose d a b => put s d (if s.pred then s.v b else s.v a)
  | .shr d a i => put s d (s.v a / 2^i)

def fetch (code : Code) (pc count : Nat) : Option (List Op) :=
  (List.range count).mapM fun k => code[pc+k]?.bind decode

def body (r : Nat) : List Op :=
  [.unordered r r,.bfe 253 r 16 1,.add3 253 r 253 252,.choose r 253 251,.shr r r 16]

def header (bias : Nat) : List Op := [.mov 251 0x7fff0000,.mov 252 bias]

def check (code : Code) :=
  decide (fetch code 1699 2 = some (header 32767)) &&
  (List.range 128).all fun r => decide (fetch code (1701+5*r) 5 = some (body r))

def execute (code : Code) (s : Lane) (pc count : Nat) :=
  (fetch code pc count).map fun ops => ops.foldl step s

-- Execute the literal loads, then each group in program order. The
-- scratch and predicate values at a group entry are not reset.
def replay (code : Code) (s : Lane) : Nat → Option Lane
  | 0 => execute code s 1699 2
  | r+1 => (replay code s r).bind fun prev => execute code prev (1701+5*r) 5

def convert (w : Nat) := Interior.pack w (nan w)

set_option maxRecDepth 8192 in
theorem localStep {r} (hr : r < 128) (s : Lane) (hi : s.v 251 = 0x7fff0000)
    (lo : s.v 252 = 32767) :
    let t := (body r).foldl step s
    t.v r = convert (s.v r) ∧ ∀ i < 253, i ≠ r → t.v i = s.v i := by
  have a : r ≠ 253 := by omega
  simp only [body,List.foldl_cons,List.foldl_nil,step,put,
    ite_eq_right a,ite_eq_right (by decide : (252:Nat) ≠ 253),
    ite_eq_right (by decide : (251:Nat) ≠ 253),hi,lo,Bool.or_self]
  refine ⟨rfl,?_⟩
  intro i h ne
  simp only [ite_eq_right ne,ite_eq_right (show i ≠ 253 by omega)]

def Trace (code : Code) :=
  ∀ s n, n ≤ 128 → ∃ t, replay code s n = some t ∧
    t.v 251 = 0x7fff0000 ∧ t.v 252 = 32767 ∧
    ∀ r < 128, t.v r = if r < n then convert (s.v r) else s.v r

theorem trace {code} (ok : check code = true) : Trace code := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  intro s n hn
  induction n with
  | zero =>
    rw [replay,execute,ok.1,Option.map_some]
    refine ⟨_,rfl,rfl,rfl,?_⟩
    intro r hr
    simp [header,step,put,show r ≠ 251 by omega,show r ≠ 252 by omega]
  | succ n ih =>
    obtain ⟨t,prev,hi,lo,regs⟩ := ih (by omega)
    rw [replay,prev,Option.bind_some,execute,ok.2 n hn,Option.map_some]
    obtain ⟨one,rest⟩ := localStep hn t hi lo
    refine ⟨_,rfl,(rest 251 (by decide) (by omega)).trans hi,
      (rest 252 (by decide) (by omega)).trans lo,?_⟩
    intro r hr
    by_cases eq : r = n
    · subst r
      rw [one,regs n hn,ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [rest r (by omega) eq,regs r hr]
    split <;> split <;> first | rfl | omega

#print axioms trace

-- The low 32 bits still encode v_mov_b32 v252, literal. Change
-- only the literal. The same decoder must accept and execute it.
def biased (c : Code) := c.setIfInBounds 1700 (two 0x7ff802ff 32768)
def flipped (c : Code) :=
  decide (fetch (biased c) 1699 2 = some (header 32768)) &&
  decide (fetch (biased c) 1701 5 = some (body 0))

def testValue (c : Code) (w : Nat) :=
  (replay c ⟨fun _ => w,false⟩ 1).map fun s => s.v 0

def WrongTie (c : Code) :=
  testValue c 0x3f808000 = some 0x3f80 ∧
  testValue (biased c) 0x3f808000 = some 0x3f81 ∧
  Masked.Grid.nearestEven 0x3f808000 = 0x3f80 ∧
  testValue c 0x3f818000 = some 0x3f82 ∧
  testValue (biased c) 0x3f818000 = some 0x3f82

set_option maxRecDepth 8192 in
theorem wrongTie {c} (ok : check c = true) (bad : flipped c = true) :
    WrongTie c := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  simp only [flipped,Bool.and_eq_true,decide_eq_true_eq] at bad
  simp only [WrongTie,testValue,replay,execute,ok.1,ok.2 0 (by decide),bad.1,
    show fetch (biased c) (1701+5*0) 5 = some (body 0) from bad.2,
    Option.map_some,Option.bind_some]
  decide +kernel

#print axioms wrongTie

-- Read an output of the *whole* conversion loop. Other register inputs
-- may be arbitrary. Independence is a theorem about this program.
def Emits (c : Code) (r w z : Nat) :=
  ∃ s t : Lane, s.v r = w ∧ replay c s 128 = some t ∧ t.v r = z

theorem emits {c r w z} (all : Trace c) (hr : r < 128) :
    Emits c r w z ↔ z = convert w := by
  constructor
  · rintro ⟨s,t,inReg,run,outReg⟩
    obtain ⟨u,same,_,_,regs⟩ := all s 128 (by decide)
    obtain rfl := Option.some.inj (run.symm.trans same)
    rw [← outReg,regs r hr,ite_eq_left hr,inReg]
  · rintro rfl
    obtain ⟨t,run,_,_,regs⟩ := all ⟨fun _ => w,false⟩ 128 (by decide)
    exact ⟨_,_,rfl,run,(regs r hr).trans (ite_eq_left hr)⟩

#print axioms emits

end Hcu.Contiguous.CastReplay
