import Std

/-! Straight-line symbolic execution of the four-wave BF16 tile. Offsets in
bytes. Operand forms outside this subset, including modifiers, fail closed. -/
namespace Hcu.Tile32

inductive Expr where
  | tid
  | mask (a : Expr) (n : Nat)
  | shr (a : Expr) (n : Nat)
  | shl (a : Expr) (n : Nat)
  | merge (a b : Expr)
  deriving DecidableEq, Repr

def Expr.eval (t : Nat) : Expr → Nat
  | .tid => t
  | .mask a n => a.eval t &&& n
  | .shr a n => a.eval t >>> n
  | .shl a n => (a.eval t <<< n) % 2^32
  | .merge a b => a.eval t ||| b.eval t

structure Plan where
  a : Expr
  b : Expr
  -- (component, byte displacement) of stores using the common address
  base : Expr
  stores : List (Nat × Nat)
  deriving DecidableEq, Repr

inductive Reg where
  | addr (e : Expr)
  | zero
  | unused
  | result (i : Nat)
  deriving DecidableEq

structure State where
  v : Nat → Reg := fun i => if i = 0 then .addr .tid else .unused
  ab : Bool := false
  d : Bool := false
  argsReady : Bool := false
  a : Option Expr := none
  b : Option Expr := none
  ready : Bool := false
  matrix : Bool := false
  gap : Nat := 0
  stores : List (Nat × Nat) := []

def State.get (s : State) (i : Nat) : Option Expr :=
  match s.v i with
  | .addr e => some e
  | _ => none

def State.put (s : State) (i : Nat) (r : Reg) : State :=
  { s with v := fun j => if j = i then r else s.v j, gap := if s.matrix then s.gap else 0 }

-- Restrict scheduling to phases with no redefinitions of outstanding
-- destinations. v[4:7] are reserved for both loads until MMAC executes.
def liftAux (s : State) : List Nat → Option Plan
  | [] => none
  | w :: tail => do
    if w == 0xbf810000 then
      guard (tail.isEmpty && s.matrix)
      return ⟨← s.a, ← s.b, ← s.get 4, s.stores.reverse⟩
    if w == 0xbf800000 then
      liftAux { s with gap := s.gap+1 } tail
    else if s.matrix then
      guard (s.gap ≥ 3)
      if 0xdc708000 ≤ w ∧ w < 0xdc709000 then
        let h :: more := tail | none
        let i := (h / 256) % 256
        guard (h == 0x00060004 + i*256 && s.v i == .result i)
        liftAux { s with stores := (i,w-0xdc708000) :: s.stores } more
      else
        guard s.stores.isEmpty
        if w == 0x28081509 then
          liftAux (s.put 4 (.addr (.merge (← s.get 9) (← s.get 10)))) tail
        else if w == 0x240a1082 then
          liftAux (s.put 5 (.addr (.shl (← s.get 8) 2))) tail
        else
          let h :: more := tail | none
          guard (w == 0xd2000004 && h == 0x04150f04)
          liftAux (s.put 4 (.addr (.merge (.shl (← s.get 4) 7) (← s.get 5)))) more
    else if w == 0xffd40000 then
      let h :: more := tail | none
      guard (h == 0x04020d04 && s.ready && s.gap ≥ 2 &&
        (List.range 4).all (fun i => s.v i == .zero))
      liftAux { s with matrix := true, gap := 0, v := fun i => if i < 4 then .result i else if i < 8 then .unused else s.v i } more
    else if w == 0xbf8c0f70 then
      guard (s.a.isSome && s.b.isSome)
      liftAux { s with ready := true, gap := 0 } tail
    else if w == 0xdc548000 then
      let h :: more := tail | none
      guard s.argsReady
      if h == 0x04000002 && s.a.isNone then
        liftAux { s with a := some (← s.get 2), gap := 0 } more
      else
        guard (h == 0x06020000 && s.b.isNone)
        liftAux { s with b := some (← s.get 0), gap := 0 } more
    else if w == 0x7e000280 then
      liftAux (s.put 0 .zero) tail
    else if [0x7e020300,0x7e040300,0x7e060300].contains w then
      liftAux (s.put (w / 2^17 % 256) (s.v 0)) tail
    else if w == 0xbf8cc07f then
      guard (s.ab && s.d)
      liftAux { s with argsReady := true, gap := 0 } tail
    else
      guard (!s.argsReady)
      if w == 0x2602008f then
        liftAux (s.put 1 (.addr (.mask (← s.get 0) 15))) tail
      else if w == 0x20040082 || w == 0x20040083 then
        liftAux (s.put 2 (.addr (.shr (← s.get 0) (w%128)))) tail
      else if w == 0x26120490 then
        liftAux (s.put 9 (.addr (.mask (← s.get 2) 16))) tail
      else if w == 0x28020309 then
        liftAux (s.put 1 (.addr (.merge (← s.get 9) (← s.get 1)))) tail
      else if w == 0x24001483 then
        liftAux (s.put 0 (.addr (.shl (← s.get 10) 3))) tail
      else
        let h :: more := tail | none
        if w == 0xc00a0002 && h == 0 && !s.ab then
          liftAux { s with ab := true, gap := 0 } more
        else if w == 0xc0060182 && h == 16 && !s.d then
          liftAux { s with d := true, gap := 0 } more
        else if w == 0xd2010008 && h == 0x04052102 then
          liftAux (s.put 8 (.addr (.merge (.mask (← s.get 2) 16) (← s.get 1)))) more
        else if w == 0xd1c8000a && h == 0x02090900 then
          liftAux (s.put 10 (.addr (.mask (.shr (← s.get 0) 4) 3))) more
        else if w == 0xd2000002 && h == 0x04010b08 then
          liftAux (s.put 2 (.addr (.merge (.shl (← s.get 8) 5) (← s.get 0)))) more
        else
          guard (w == 0xd2000000 && h == 0x04010b01)
          liftAux (s.put 0 (.addr (.merge (.shl (← s.get 1) 5) (← s.get 0)))) more

def lift (words : List Nat) := liftAux {} words

end Hcu.Tile32
