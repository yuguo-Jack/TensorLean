import Hcu.Gfx.Vector
import Hcu.Reconstruct.Masked

namespace Hcu.Gfx

structure Fragment where
  e : Nat
  idx : Nat
  k : Nat
  deriving Inhabited, BEq, Repr

-- Each row/column consumes four groups of four halves from distinct
-- lanes. Missing A is legal only if all four groups are explicitly zero.
def fragment (x y : Vec) (b : Bool) (r : Nat) : Result (Option Fragment) := do
  let mut first := none
  for u in [:4] do
    let l := r+16*u
    match x[l]!,y[l]! with
    | .num 0,.num 0 =>
      if b || first.isSome then throw "partially zero fragment"
    | .input side e i k,.input side' e' i' k' =>
      unless side == b && side' == b && e == e' && i == i' && k' == k+2 do
        throw "nonconsecutive component"
      if u == 0 then first := some (Fragment.mk e i k)
      let some f := first | throw "mixed zero and real"
      unless e == f.e && i == f.idx && k == f.k+8*u do throw "fragment layout"
    | _,_ => throw s!"wrong fragment type {l}"
  return first

def ordinal (k : Nat) := k/32*32 + k%32/4*16

-- Appending the sixteen products uses exactly the next 16 physical
-- positions of logicalK. Together with orderK this also excludes repeats.
theorem appended (k t : Nat) (hk : k%32 = 0 ∨ k%32 = 4) (ht : t < 16) :
    128*(ordinal k/128) + Hcu.Masked.logicalK (ordinal k%128+t)
      = k + 8*(t/4) + t%4 ∧ ordinal k%128+t < 128 := by
  unfold ordinal Hcu.Masked.logicalK
  omega

def extend (p n : Nat) (old : Cell) : Result Cell := do
  match old with
  | .num 0 => unless n == 0 do throw "missing first term"
  | .dot q m => unless p == q && n == m do throw "mixed/duplicate/skipped dot"
  | _ => throw "illegal accumulator"
  return .dot p (n+16)

theorem previous {p n old c} (ok : extend p n old = .ok c) :
    (old = .num 0 ∧ n = 0 ∨ old = .dot p n) ∧ c = .dot p (n+16) := by
  cases old <;> simp [extend,Except.bind,bind,pure,Except.pure] at ok ⊢
  all_goals split at ok <;> simp_all
  split at ok <;> simp_all

def mmac (a : Input) (w : Wave) (i : Ins) : Result Wave := do
  unless w.exec == full do throw "partial MMAC"
  w.readV i.a 2
  w.readV i.b 2
  w.readV i.dst 4
  let mut rows : Array (Option Fragment) := #[]
  let mut cols : Array Fragment := #[]
  for j in [:16] do
    rows := rows.push (← fragment w.v[i.a]! w.v[i.a+1]! false j)
    let some b ← fragment w.v[i.b]! w.v[i.b+1]! true j | throw "empty B"
    unless b.k%32 == 0 || b.k%32 == 4 do throw "bad slab offset"
    if j != 0 && b.k != cols[0]!.k then throw "mixed B K"
    cols := cols.push b
  let mut wave := w
  for d in [:4] do
    let mut out := w.v[i.dst+d]!
    for l in [:64] do
      let b := cols[4*d+l/16]!
      match rows[l%16]! with
      | none => unless out[l]! == .num 0 do throw "nonzero padded accumulator"
      | some r =>
        unless r.k == b.k && r.e == b.e do throw "crossed K/expert"
        let p := (r.e*a.shape.m+r.idx)*a.n+b.idx
        out := out.set! l (← extend p (ordinal b.k) out[l]!)
    wave := wave.writeV (i.dst+d) out
  return wave

end Hcu.Gfx
