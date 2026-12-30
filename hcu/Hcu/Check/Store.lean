import Hcu.Check.MaskedGrid

/-!
The final eight store windows of the two public gfx938 masked kernels.
Interpret a single participating lane. Each window starts with eight free
accumulator words in consecutive VGPRs and one live row predicate (s[2:3]).
The address instructions kill their VGPR destinations and possibly that
predicate. Their address values, EXEC at entry and the intervening code
are checked by the separate full-trace interpreter.
-/
namespace Hcu.Masked.Store
open Grid

inductive Expr where
  | input (reg : Nat)
  | bit16 (x : Expr)
  | bias (x b : Expr)
  | shift (x : Expr)
  | mask (x : Expr)
  | pair (lo hi : Expr)
  | dead
  deriving DecidableEq, Repr

def eval (reg : Nat → Nat) (valid : Bool) : Expr → Nat
  | .input d => reg d
  | .bit16 x => (eval reg valid x / 65536) % 2
  | .bias x b => (eval reg valid x + eval reg valid b + 32767) % 2^32
  | .shift x => eval reg valid x / 65536
  | .mask x => if valid then eval reg valid x else 0
  | .pair l h => eval reg valid l % 65536 + 65536 * (eval reg valid h % 65536)
  | .dead => 0

def cast (d : Nat) := Expr.mask (.shift (.bias (.input d) (.bit16 (.input d))))
def expected (d : Nat) := Expr.pair (cast (d+4)) (cast d)

structure State where
  regs : List Expr
  tmp : Option (Nat × Expr) := none
  live : Bool := true
  addressStage : Nat := 0

def val (s : State) (i : Nat) : Expr := s.regs[i]?.getD .dead
def put (s : State) (i : Nat) (v : Expr) := {s with regs := s.regs.set i v}

-- Decoding is restricted to the instruction forms actually used. No fall-through
-- for unknown ALU instructions, loads or control flow inside the window.
def step (base : Nat) (s : State) (w y : Nat) : Option (Nat × State) := do
  let d := w % 256
  let i := d - base
  let x := val s i
  if w = 0x2284829f then
    guard (s.addressStage == 0 && !s.tmp.any (fun t => t.1 == 66))
    return (1,{s with addressStage := 1})
  if w = 0xd28f0000 + base + 4 && y = 0x28281 then
    guard (s.addressStage == 1)
    return (2,{put (put s 4 .dead) 5 .dead with addressStage := 2})
  if w / 65536 = 0xd119 || w / 65536 = 0xd11c then
    let carry := w / 65536 == 0xd11c
    let pair := w / 256 % 256
    guard (base > 16 && pair == (if base == 57 then 0 else if base%16 == 1 then 2 else 8))
    guard (s.addressStage == (if carry then 3 else 2))
    guard (d == base + (if carry then 5 else 4))
    let src := if base > 48 then 68 else if base > 32 then 50 else 34
    guard (y == 256 + src - (if carry then 1 else 0) +
      512*(256+d) + (if carry then 262144*pair else 0))
    return (2,{put s i .dead with live := s.live && pair != 2, addressStage := s.addressStage+1})
  if w = 0x321a1b12 || w = 0x381c1d11 || w = 0x320a0b12 || w = 0x380c0d11 then
    let dst := (w / 131072) % 256
    guard (s.addressStage == (if dst == base + 4 then 2 else 3) &&
      (dst == base + 4 || dst == base + 5) && (dst == base+4) == (w / 0x1000000 == 0x32))
    return (1,{put s (dst-base) .dead with addressStage := s.addressStage+1})
  if w / 256 = 0xd1c800 then
    let r := y % 256
    guard (d == (if base == 57 then 66 else if base%16 == 1 then base+8 else base+10))
    guard (y == 0x2052100 + r && base ≤ r && r < base+8 && d ≥ base+8 && s.tmp.isNone)
    return (2,{s with tmp := some (d, .bit16 (val s (r-base)))})
  if w / 0x1000000 = 0x20 then
    let r := w / 512 % 256
    guard (w == 0x20000090 + 0x20200*r && base ≤ r && r < base+8)
    return (1,put s (r-base) (.shift (val s (r-base))))
  guard (base ≤ d && d < base+8)
  if w = 0xd1ff0000 + d then
    let (r,b) ← s.tmp
    guard (y == 256+d + 512*(256+r) + 262144*59)
    return (2,{put s i (.bias x b) with tmp := none})
  if w = 0xd1000000 + d then
    guard (y == 128 + 512*(256+d) + 262144*2 && s.live)
    return (2,put s i (.mask x))
  if w = 0xd1ed0000 + d then
    guard (i < 4 && y == 256+d + 512*(256+d+4) + 262144*60)
    return (2,put s i (.pair (val s (i+4)) x))
  none

def walk (base : Nat) : Nat → List Nat → State → Option (List Expr)
  | 0, [_], s => if s.tmp.isNone && s.addressStage == 4 then some (s.regs.take 4) else none
  | n+1, w::y::t, s => do
    let (size,s') ← step base s w y
    walk base n (if size == 1 then y::t else t) s'
  | _, _, _ => none

def branch (j : Nat) := [0x12a0,0x13e8,0x1590,0x16c4,0x186c,0x19a0,0x1b48,0x1c74][j]?.getD 0
def start (j : Nat) := 57 - 8*j

def project (ws : List Nat) (small : Bool) (j : Nat) : Option (List Expr) := do
  let pc := (branch j - (if small then 48 else 0)) / 4
  let base := start j
  let size := if j < 6 then 73 else 71
  let guardWord := if j = 7 then (if small then 0xbf88f959 else 0xbf88f94a) else 0xbf880000 + size
  let saved ← [0xbe882000,0xbe842008,0xbe8a2008,0xbe842008,0xbe8a2008,0xbe842008,
    0xbe88200a,0xbe802004][j]?
  let window := ws.drop (pc-1)
  guard (window.take 2 == [saved,guardWord])
  let after := if j = 7 then (if small then 0xbf82f911 else 0xbf82f902)
    else 0x87fe007e + 256*(saved / 65536 % 128)
  guard ((window.drop size).take 3 ==
    [0xdc7c8000 + 256*(j%2), 0x7f0000 + 256*base + (base+4),after])
  -- The last step may be one word. Give it the store opcode as lookahead.
  walk base 40 ((window.drop 2).take (size-1))
    ⟨(List.range 8).map fun i => .input (base+i), none, true, 0⟩

def packet (j : Nat) := (List.range 4).map fun i => expected (start j+i)

def constants (ws : List Nat) (small : Bool) :=
  (ws.drop (if small then 67 else 64)).take 3 == [0xb03b7fff,0xbebc00ff,0x05040100]

def check (ws : List Nat) (small : Bool) :=
  constants ws small &&
  (List.range 8).all fun j => decide (project ws small j = some (packet j))

def half (reg : Nat → Nat) (valid : Bool) (d : Nat) :=
  if valid then nearestEven (reg d) else 0

def Correct (ws : List Nat) (small : Bool) : Prop :=
  constants ws small = true ∧
  ∀ j, j < 8 → ∀ i, i < 4 →
    ∃ e, (project ws small j).bind (fun xs => xs[i]?) = some e ∧
    ∀ reg : Nat → Nat, (∀ r, 1 ≤ r → r ≤ 64 → reg r < 0xff800000) →
    ∀ valid : Bool, eval reg valid e =
      half reg valid (start j+i+4) + 65536 * half reg valid (start j+i)

theorem certify {ws small} (ok : check ws small = true) : Correct ws small := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  intro j hj i hi
  refine ⟨expected (start j+i),?_,?_⟩
  · rw [ok.2 j (List.mem_range.mpr hj)]
    simp [packet,hi]
  intro reg finite valid
  have component (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ 64) :
      eval reg valid (cast d) % 65536 = half reg valid d := by
    have h := epilogue_ok (reg d) (finite d hd hd')
    have lim : epilogue (reg d) < 65536 := by unfold epilogue; omega
    cases valid
    · simp [cast,eval,half]
    · change epilogue (reg d) % 65536 = nearestEven (reg d)
      rw [Nat.mod_eq_of_lt lim,h]
  unfold start expected
  rw [eval,component _ (by omega) (by omega),component _ (by omega) (by omega)]

end Hcu.Masked.Store
