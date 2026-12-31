import Hcu.Check.Raw

namespace Hcu.Contiguous.ALU
open Hcu.Attention.Raw

-- A single register is a + b*s68 + c*s78 + d*s79. s68 is the
-- doubled pitch of A. s78 and s79 split the byte pitch of B.
-- The last three variables are symbolic, with a no-overflow premise.
structure Expr where
  k : Nat
  a : Nat := 0
  i : Nat := 0
  o : Nat := 0
  deriving Inhabited, DecidableEq, Repr

def val (k : Nat) : Expr := {k}
def Expr.eval (v : Expr) (pitch index offset : Nat) :=
  v.k + v.a*pitch + v.i*index + v.o*offset

def Expr.const (v : Expr) : Option Nat := do
  guard (v.a + v.i + v.o == 0)
  return v.k

def plus (x y : Expr) := Expr.mk ((x.k + y.k)%radix) (x.a+y.a) (x.i+y.i) (x.o+y.o)

-- Slots 0..127 for lane projections of scalar predicate pairs,
-- 256..511 for VGPRs. Live-ins other than v246 fail closed.
abbrev File := Array (Option Expr)
def src (f : File) (x lit : Nat) : Option Expr :=
  if x == 255 then some (val lit)
  else if 128 ≤ x && x ≤ 192 then some (val (x-128))
  else if x < 128 || (256 ≤ x && x < 512) then f[x]!
  else none

def step (f : File) (word : Nat) : Option File := do
  let lo := word % radix
  let hi := word / radix - 1
  let tag := lo / 2^25
  let x := lo%512
  let y := lo/512%256
  let dst := 256 + lo/131072%256
  if lo == 0x8e448124 then
    guard (word < radix)
    return f.set! 68 (some {k := 0, a := 1})
  if lo/2^23 == 0x10f then
    guard (word < radix)
    let a ← src f (lo%256) hi
    let b ← src f (lo/256%256) hi
    return f.set! (lo/65536%128) (some (val ((← a.const) ||| (← b.const))))
  if lo/2^28 == 13 then
    guard (word ≥ radix)
    let op := lo / 256
    let r := lo%256
    let a := hi%512
    let b ← src f (hi/512%512) 0
    let m := hi/262144%512
    if op == 0xd28500 then
      guard (hi < 262144)
      let k ← b.const
      let out ← match a with
        | 68 => do
          guard (f[68]! == some (Expr.mk 0 1 0 0))
          pure (Expr.mk 0 k 0 0)
        | 78 => pure (Expr.mk 0 0 k 0)
        | 79 => pure (Expr.mk 0 0 0 k)
        | _ => none
      return f.set! (256+r) (some out)
    let v ← src f a 0
    if op == 0xd0ca00 then
      guard (hi < 262144 && r < 128)
      let equal := (← v.const) == (← b.const)
      return f.set! r (some (val (if equal then 1 else 0)))
    let out ← match op with
      | 0xd10000 => do
        let bit ← src f m 0
        guard (hi < 2^27 && m < 128)
        pure (if (← bit.const) == 0 then v else b)
      | 0xd29d00 => do
        guard (hi < 262144)
        pure (val ((radix + (← v.const) - (← b.const)) % radix))
      | 0xd1fe00 => do
        guard (hi < 2^27 && 128 ≤ m && m < 160)
        pure (val ((((← v.const)+(← b.const)) <<< (m-128))%radix))
      | _ => none
    return f.set! (256+r) (some out)
  guard ((word ≥ radix) == (x == 255))
  let a ← src f x hi
  if tag == 0x3f then
    guard (y == 1)
    return f.set! dst (some a)
  let b ← src f (256+y) hi
  let out ← match tag with
    | 0x10 => do pure (val ((← b.const) >>> ((← a.const)%32)))
    | 0x12 => do
      let sh := (← a.const)%32
      if sh == 0 then pure b else pure (val (((← b.const) <<< sh)%radix))
    | 0x13 => do pure (val ((← a.const) &&& (← b.const)))
    | 0x19 | 0x34 => pure (plus a b)
    | 0x1a => do pure (val ((radix+(← a.const)-(← b.const))%radix))
    | 0x08 => do pure (val (((← a.const)%2^24 * ((← b.const)%2^24))%radix))
    | _ => none
  return f.set! dst (some out)

def run (c : Code) (tid : Nat) (spans : List (Nat × Nat)) : Option File := do
  let mut f := (Array.replicate 512 none).set! 502 (some (val tid))
  for (first,last) in spans do
    for pc in [first:last] do
      let word ← c[pc]?
      f ← step f word
  return f

def lane (c : Code) (t : Nat) := run c t [(147,184),(231,291),(328,348),(463,469)]
def tail (c : Code) (t : Nat) := run c t [(1447,1452),(1482,1495)]

end Hcu.Contiguous.ALU
