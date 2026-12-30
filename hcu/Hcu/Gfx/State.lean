import Hcu.Gfx.Decode
import Hcu.Check.MaskedGrid

namespace Hcu.Gfx
open Hcu.Masked.Grid

abbrev U : Nat := 4294967296
abbrev W : Nat := 18446744073709551616
abbrev full : Nat := 18446744073709551615
abbrev Result := Except String

-- Separate, aligned, disjoint bases. Each low word is close to carry.
def base (n : Nat) := n * (2*U) - 256
def sign (v : Nat) : Int := if v < U/2 then v else (v : Int) - U
def bits (v : Int) (m : Nat := U) := (v % (m : Int)).toNat

structure Input where
  shape : Shape
  small : Bool
  -- Only the first two masks may be nonempty. The extra two groups
  -- reproduce both upstream BF16 tail-spill launches.
  trailingEmpty : Bool

def Input.groups (a : Input) := if a.trailingEmpty then 4 else 2

def Input.n (a : Input) := 256*a.shape.panels
def Input.k (a : Input) := 128*a.shape.depth

-- The dot counter denotes a prefix in the physical logicalK order.
-- A numeric zero also models a deliberately cleared input or accumulator.
inductive Cell where
  | empty
  | num (x : Nat)
  | input (isB : Bool) (expert index k : Nat)
  | dot (out count : Nat)
  | tie (out count : Nat)
  | bias (out count : Nat)
  | half (out count : Nat)
  | pair (low high : Cell)
  deriving Inhabited, BEq, Repr

abbrev Vec := Array Cell
def blank : Vec := Array.replicate 64 .empty

structure Wave where
  id : Nat
  pc : Nat := 0
  s : Array Nat
  v : Array Vec
  scc : Option Bool := none
  -- Newest first. A store/no-register entry still consumes a count.
  vm : List (Nat × Nat) := []
  lg : List (Nat × Nat) := []
  deriving Inhabited

def init (bid w : Nat) : Wave :=
  let s := (((((Array.replicate 128 U).set! 4 (base 1 % U)).set! 5 (base 1/U)).set! 6 bid).set! 126 (U-1)).set! 127 (U-1)
  let lanes := (Array.range 64).map (fun l => Cell.num (64*w+l))
  ⟨w,0,s,(Array.replicate 256 blank).set! 0 lanes,none,[],[]⟩

def Wave.clear (w : Wave) (r size : Nat) : Bool :=
  let disjoint := fun (p : Nat × Nat) => p.2 == 0 || r+size ≤ p.1 || p.1+p.2 ≤ r
  w.vm.all disjoint && w.lg.all disjoint

def Wave.getS (w : Wave) (r : Nat) (wide : Bool := false) (lit : Nat := 0) : Result Nat := do
  if r ≥ 128 then
    if r ≤ 192 then return r-128
    if r ≤ 208 then return (if wide then W else U) - (r-192)
    if r == 246 then return 0x40800000
    if r == 255 then return lit
    throw s!"unsupported source {r}"
  unless w.clear r (if wide then 2 else 1) do throw s!"unready s{r}"
  let x := w.s[r]?.getD U
  unless x < U do throw s!"undefined s{r}"
  unless wide do return x
  let y := w.s[r+1]?.getD U
  unless y < U do throw s!"undefined high s{r+1}"
  return x+U*y

def Wave.putS (w : Wave) (r v : Nat) (wide : Bool := false) : Result Wave := do
  let count := if wide then 2 else 1
  unless r+count ≤ 128 && w.clear r count do throw s!"scalar clobber s{r}"
  let s := w.s.set! r (v%U)
  return {w with s := if wide then s.set! (r+1) (v/U%U) else s}

def Wave.exec (w : Wave) := w.s[126]! + U*w.s[127]!
def Wave.readV (w : Wave) (r count : Nat) : Result Unit := do
  unless r+count ≤ 256 && w.clear (256+r) count do throw s!"unready v{r}"
def Wave.writeV (w : Wave) (r : Nat) (v : Vec) : Wave := {w with v := w.v.set! r v}

def inputWord (a : Input) (addr : Nat) : Result Nat := do
  let s := a.shape
  unless addr%4 == 0 do throw "unaligned SGPR load"
  if addr == base 5 then return s.left
  if addr == base 5+4 then return s.right
  if a.trailingEmpty && (addr == base 5+8 || addr == base 5+12) then return 0
  unless base 1 ≤ addr && addr ≤ base 1+64 do throw "kernarg bounds"
  let off := (addr-base 1)/4
  if off < 8 then
    let ptr := base (2+off/2)
    return if off%2 == 0 then ptr%U else ptr/U
  match off with
  | 8 => return a.groups
  | 9 => return s.m
  | 10 => return a.n
  | 11 => return a.k
  | 12 => return s.panels
  | 13 | 14 => return 0
  | 16 => return s.grid
  | _ => throw "kernarg padding"

def scalarAlu (w : Wave) (i : Ins) : Result Wave := do
  let o := i.op
  let wide := [0x10b,0x10d,0x10f,0x111,0x113,0x11d].contains o
  let x ← w.getS i.a wide i.lit
  let y ← w.getS i.b (wide && o != 0x11d) i.lit
  let m := if wide then W else U
  let mut flag := w.scc
  let mut v := 0
  if o == 0x10a || o == 0x10b then
    let some take := flag | throw "undefined SCC select"
    v := if take then x else y
  else if o == 0x100 || o == 0x104 then
    if o == 0x104 && flag.isNone then throw "undefined SCC carry"
    v := x + y + (if o == 0x104 && flag == some true then 1 else 0)
    flag := some (decide (v ≥ U))
  else if o == 0x102 || o == 0x103 then
    let z := if o == 0x102 then sign x + sign y else sign x - sign y
    v := bits z
    flag := some (sign v != z)
  else if o == 0x106 || o == 0x108 then
    let first := if o == 0x106 then decide (sign x < sign y) else decide (sign x > sign y)
    flag := some first
    v := if first then x else y
  else if o == 0x124 then v := x*y
  else if o == 0x12d then v := bits (sign x * sign y) W / U
  else if o == 0x12c then v := x*y/U
  else
    v ← match o with
    | 0x10d => pure (x &&& y)
    | 0x10e | 0x10f => pure (x ||| y)
    | 0x110 | 0x111 => pure (x ^^^ y)
    | 0x113 => pure (x &&& (full-y))
    | 0x11c | 0x11d => pure (x <<< (y % (if wide then 64 else 32)))
    | 0x11e => pure (x >>> (y%32))
    | 0x120 => pure (bits (sign x / (2^(y%32) : Int)))
    | _ => throw "unknown SOP2"
    flag := some (v%m != 0)
  ({w with scc := flag} : Wave).putS i.dst v wide

def branchTaken (w : Wave) (o : Nat) : Result Bool := do
  match o with
  | 0xbf82 => return true
  | 0xbf84 | 0xbf85 =>
    let some f := w.scc | throw "undefined SCC branch"
    return f == (o == 0xbf85)
  | 0xbf86 | 0xbf87 =>
    return ((← w.getS 106 true) == 0) == (o == 0xbf86)
  | 0xbf88 => return w.exec == 0
  | _ => throw "unknown branch"

-- w.pc already points to the sequential successor.
def scalar (a : Input) (w : Wave) (i : Ins) : Result Wave := do
  match i.kind with
  | .nop => return w
  | .vm => return {w with vm := w.vm.take i.lit}
  | .lg => return {w with lg := []}
  | .jump =>
    unless ← branchTaken w i.op do return w
    let some dest := target (w.pc-1) i.lit | throw "bad jump"
    return {w with pc := dest}
  | .sload =>
    let addr := (← w.getS i.a true)+i.lit
    let mut s := w
    for t in [:i.op] do
      s ← s.putS (i.dst+t) (← inputWord a (addr+4*t))
    return {s with lg := (i.dst,i.op)::s.lg}
  | .scalar => scalarAlu w i
  | .unary =>
    let x ← w.getS i.a (i.op != 0 && i.op != 8) i.lit
    if i.op == 0 || i.op == 1 then return ← w.putS i.dst x (i.op == 1)
    if i.op == 8 then
      unless x == 1 do throw "unsupported brev operand"
      return ← w.putS i.dst (U/2)
    let old := w.exec
    let e := old &&& (if i.op == 35 then full-x else x)
    let w ← w.putS i.dst old true
    let w ← w.putS 126 e true
    return {w with scc := some (e != 0)}
  | .immediate =>
    if i.op == 0x160 then return ← w.putS i.dst i.lit
    return {w with scc := some (decide (sign (← w.getS i.dst) > (i.lit : Int)))}
  | .compare =>
    let x ← w.getS i.a
    let y ← w.getS i.b
    let f := match i.op with
    | 0xbf02 => decide (sign x > sign y)
    | 0xbf03 => decide (sign x ≥ sign y)
    | 0xbf04 => decide (sign x < sign y)
    | 0xbf05 => decide (sign x ≤ sign y)
    | 0xbf06 => x == y
    | _ => decide (x ≥ y)
    return {w with scc := some f}
  | _ => throw "not SALU"

end Hcu.Gfx
