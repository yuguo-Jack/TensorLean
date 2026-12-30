import Hcu.Check.Output

/-! The two visits to a backward MMAC have the same PC and different
operands at runtime. Keep the entire sequence, including multiplicity.
Steps name register pairs, not presumed coordinates in Q, K or V. -/
namespace Hcu.Attention.History
open Output

inductive Action
  | mac (pc left right : Nat)
  | rescale
  deriving DecidableEq, Inhabited, Repr

abbrev Chain := List Action

-- The four output MMACs for a 64-wide reduction are ten instructions
-- apart in the forward loop. PC offsets 0/1/3/4 select the B pair.
def forward (pc : Nat) (second : Bool) : Chain :=
  let j := pc - 659
  let c := j - j/3
  (List.range 4).map fun t =>
    let a := if second then [65,55,57,29][t]! else [24,63,65,67][t]!
    let b := if second then 33+2*c else if t == 0 && c < 2 then 14+2*c
             else if t == 0 then 55+2*(c-2) else 55+2*c
    .mac ((if second then 629 else 398)+10*t+j) a b

-- The backward kernels advance by fourteen instructions per K slice.
-- Slots 0/1/7/8 and 2/3/5/6 source opposite row halves.
def backward (o : Port) (pc : Nat) : Chain :=
  let (last,a0,a1,b) := match o with
    | .dv => (827,185,193,177)
    | .dk => (1037,120,145,112)
    | _ => (786,87,95,79)
  let j := pc - last
  let a := if j ≥ 2 && j ≤ 6 then a1 else a0
  let c := if j < 4 then j%2 else 2+(j-5)%2
  (List.range 4).map fun t => .mac (pc-42+14*t) (a+2*t) (b+2*c)

def schedule (o : Port) (pc : Nat) : Chain :=
  if o = .out then forward pc false ++ [.rescale] ++ forward pc true
  else backward o pc ++ backward o pc

-- The interpreter below allows an arbitrary local MMAC operation and
-- a different set of operand values at each dynamic visit.
variable {α : Type}

def eval (mac : Nat → Nat → Nat → Nat → α → α) (scale : α → α) :
    Chain → Nat → α → α
  | [],_,a => a
  | .rescale :: xs,i,a => eval mac scale xs i (scale a)
  | .mac pc l r :: xs,i,a => eval mac scale xs (i+1) (mac i pc l r a)

set_option maxRecDepth 4096 in
theorem splitAt (mac : Nat → Nat → Nat → Nat → α → α) (scale : α → α)
    (pc : Nat) (z : α) (o : Port) :
    eval mac scale (schedule o pc) 0 z =
      if o = .out then
        eval mac scale (forward pc true) 4 (scale (eval mac scale (forward pc false) 0 z))
      else eval mac scale (backward o pc) 4 (eval mac scale (backward o pc) 0 z) := by
  unfold schedule
  split <;> rfl

-- Exact integer contribution model. The theorem does not assume that
-- floating point MMAC is exact. That requires a separate error theorem.
def add (x : Nat → Int) (i _ _ _ : Nat) (a : Int) := a + x i

def four (x : Nat → Int) (i : Nat) := x i + x (i+1) + x (i+2) + x (i+3)

theorem sum (pc : Nat) (o : Port) (x : Nat → Int) (w : Int) :
    eval (add x) (w * ·) (schedule o pc) 0 0 =
      (if o = .out then w * four x 0 else four x 0) + four x 4 := by
  rw [splitAt]
  split
  · change ((((w * ((((0 : Int)+x 0)+x 1)+x 2+x 3))+x 4)+x 5)+x 6)+x 7 = _
    simp only [Int.zero_add, four, Int.add_assoc]
  · change ((((((((0 : Int)+x 0)+x 1)+x 2)+x 3)+x 4)+x 5)+x 6)+x 7 = _
    simp only [Int.zero_add, four, Int.add_assoc]

end Hcu.Attention.History
