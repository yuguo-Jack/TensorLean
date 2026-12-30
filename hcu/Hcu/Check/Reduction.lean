import Std

/-!
One straight-line K=128 compute slice, with 16 B loads and 16 LDS reads.
All operands are checked in encoding order. This is a register-dependency
check, conditional on the wait and arrival contract; no address or rounding
claim is made here. Additional instructions must be independent address ALU.
-/
namespace Hcu.Reduction

def breg (q : Nat) := if q = 0 then 65 else 113 + 4*q
def areg (j : Nat) := if j < 32 then 177 else 65
def accum (j : Nat) := 61 - 4*(j%32/2)
def request (j : Nat) := j/32*4 + j%8/2
def threshold (j : Nat) := 12 - j/32*4

def operandWord (j : Nat) :=
  256 + areg j + 2*(j%2) + 512*(256 + breg (request j) + 2*(j%2)) +
    262144*(256 + accum j)

structure Score where
  loads : Nat := 0
  reads : Nat := 0
  mmacs : Nat := 0
  waits : Nat := 0
  ready : Bool := false
  deriving DecidableEq

def terminal : Score := ⟨16,16,128,4,true⟩

-- Address ALU may not clobber a live operand. In the load prefix
-- the only writes other than v69 are to future (not yet issued) bases.
def free (s : Score) (v : Nat) : Bool :=
  v == 69 || (v == 181 && s.loads == 16) ||
  (s.loads < 16 && 117 ≤ v && v ≤ 173 && breg s.loads ≤ v) ||
  (s.mmacs ≥ 32 && (v == 117 || (v == 65 && s.reads*8 == s.mmacs)))

def step (s : Score) (ins : List Nat) : Option Score := do
  let j := s.mmacs
  match ins with
  | [0xe05c1000,h] =>
    guard (s.loads < 16 && j == 0 && s.waits == 0 &&
      h/256 == 0x800700 + breg s.loads)
    return {s with loads := s.loads+1}
  | [0xd9fe0000,h] =>
    guard (j < 128 && s.waits == j/32+1 && j == 8*s.reads && h/256 == 65536*areg j)
    return {s with reads := s.reads+1, ready := false}
  | [0xbf8cc07f] =>
    guard (s.reads*8 == j+8 && !s.ready)
    return {s with ready := true}
  | [w] =>
    if w ≥ 0xbf8c0f70 && w ≤ 0xbf8c0f7f then
      guard (s.loads == 16 && j < 128 && j == 32*s.waits &&
        w == 0xbf8c0f70 + threshold j)
      return {s with waits := s.waits+1}
    guard (w == 0xbf800000 || ([0x8e0d,0x8e0c,0x810c].contains (w/65536) &&
      w%256 < 255 && w/256%256 < 255) || (w/2^25 == 0x34 && w%512 < 128 && free s (w/2^17%256)))
    return s
  | [w,h] =>
    if w/256 == 0xffd400 then
      guard (s.ready && j < 128 && s.reads == j/8+1 && s.waits == j/32+1 &&
        w == 0xffd40000 + accum j && h == operandWord j)
      return {s with mmacs := j+1}
    guard ((w/2^25 == 0x34 && w%512 == 255 && free s (w/2^17%256)) ||
      (w == 0xd2000045 && h == 0x05bd1545) || (w == 0xd1ff0045 && h == 0x0032d368))
    return s
  | _ => none

def run (ins : List (List Nat)) := ins.foldlM step ({} : Score)

-- Local FIFO assumption. Threshold alone is insufficient: this premise
-- requires that unfinished B requests are a suffix in issue order.
def Suffix (done : Nat → Bool) := ∀ i j, i ≤ j → j < 16 → done j = true → done i = true

def pending (done : Nat → Bool) := ((List.range 16).filter (fun i => !done i)).length

theorem ready {j : Nat} (hj : j < 128) (done : Nat → Bool) (fifo : Suffix done)
    (wait : pending done ≤ threshold j) : done (request j) = true := by
  apply Classical.byContradiction
  intro bad
  let r := request j
  have bound : r + threshold j < 16 := by unfold r request threshold; omega
  have decomp : List.range 16 = List.range r ++
      (List.range (16-r)).map (fun i => r+i) := by
    rw [← List.range_add, Nat.add_sub_of_le (by omega : r ≤ 16)]
  have suffix : (((List.range (16-r)).map (fun i => r+i)).filter (fun i => !done i)) =
      (List.range (16-r)).map (fun i => r+i) := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp ha
    cases h : done (r+a) with
    | false => rfl
    | true => exact False.elim (bad (fifo r (r+a) (by omega) (by omega) h))
  unfold pending at wait
  rw [decomp,List.filter_append,suffix,List.length_append,List.length_map,List.length_range] at wait
  omega

def scrambled (i : Nat) : Bool := i != 0

theorem counterexample : pending scrambled ≤ threshold 0 ∧ scrambled (request 0) = false := by
  decide +kernel

def Checked (words : List Nat) (ins : List (List Nat)) : Prop :=
  ins.flatten = words ∧ run ins = some terminal ∧
  ∀ j, j < 128 → request j < 16 ∧ accum j + 3 ≤ 64 ∧
    ∀ done : Nat → Bool, Suffix done → pending done ≤ threshold j → done (request j) = true

theorem checked {words : List Nat} {ins : List (List Nat)}
    (bytes : ins.flatten = words) (ok : run ins = some terminal) : Checked words ins := by
  refine ⟨bytes,ok,?_⟩
  intro j hj
  exact ⟨by unfold request; omega, by unfold accum; omega,ready hj⟩

end Hcu.Reduction
