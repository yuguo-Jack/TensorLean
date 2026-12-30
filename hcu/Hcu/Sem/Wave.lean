import Hcu.ISA.Decode

/-!
One full wave, implicit v0 = lane. EXEC is represented by the length of an
active prefix. We allow a single predicate on the original lane id, before
any shift. No register can change EXEC again. An empty wave branches as a unit.
A read returns a symbolic reference to the input word. Only that unmodified
value may reach a store. This projection supports at most one load and store
per lane. Failure to establish readiness returns none, never a hardware fault.
-/
namespace Hcu.Gfx938

structure Trace where
  src : Option Nat := none
  dst : Option Nat := none
  deriving DecidableEq, Repr

inductive Phase where
  | absent | pending | ready
  deriving DecidableEq, Repr

structure State where
  v0 : Nat
  vcc : Option Nat := none
  active : Nat := 64
  masked : Bool := false
  shifted : Bool := false
  args : Phase := .absent
  v1 : Phase := .absent
  trace : Trace := {}
  deriving Repr

def step (i : Nat) (s : State) : Instr → Option State
  | .cmpGT k => do
    guard (!s.shifted && !s.masked)
    return { s with vcc := some k }
  | .saveExec => do
    guard (!s.masked && s.args == .absent)
    let k ← s.vcc
    return { s with active := min 64 k, masked := true }
  | .args => do
    guard (s.args == .absent)
    return { s with args := .pending }
  | .waitScalar =>
    some { s with args := if s.args == .pending then .ready else s.args }
  | .shl k =>
    some { s with shifted := true, v0 := if i < s.active then (s.v0 * 2^k) % 2^32 else s.v0 }
  | .load => do
    if i ≥ s.active then return s
    guard (s.args == .ready && s.v1 == .absent)
    return { s with v1 := .pending, trace.src := some s.v0 }
  | .waitVector =>
    some { s with v1 := if s.v1 == .pending then .ready else s.v1 }
  | .store => do
    if i ≥ s.active then return s
    guard (s.args == .ready && s.v1 == .ready && s.trace.dst.isNone)
    return { s with trace.dst := some s.v0 }
  | .nop => some s
  | _ => none

-- Validate even untaken branches. An offset into a literal is never a cut.
def boundary (n : Nat) : List Instr → Bool
  | [] => false
  | op :: tail => n == 0 || (op.width ≤ n && boundary (n - op.width) tail)

-- skip counts dwords, not instructions. Only the last instruction may be an end.
def run (i : Nat) (s : State) (skip : Nat) : List Instr → Option Trace
  | [] => none
  | op :: tail => do
    if skip != 0 then
      guard (op.width ≤ skip)
      run i s (skip - op.width) tail
    else
      match op with
      | .branchEmpty d =>
        guard (boundary d tail)
        run i s (if s.active == 0 then d else 0) tail
      | .halt =>
        guard (tail.isEmpty && s.v1 != .pending && s.args != .pending)
        return s.trace
      | other => run i (← step i s other) 0 tail

def execute (words : List Nat) (i : Nat) : Option Trace :=
  (decode words).bind (run i { v0 := i } 0)

end Hcu.Gfx938
