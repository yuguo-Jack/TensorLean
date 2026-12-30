import Std

/-!
The first gfx938 profile admits only the operand forms listed below. The input
is a sequence of little-endian dwords from the selected function, NOT textual
assembly. Unknown modifiers, truncated instructions and spare words fail closed.
-/
namespace Hcu.Gfx938

inductive Instr where
  | movK (value : Nat)  -- nonnegative signed 16-bit immediate into s0
  | cmpS0
  | cmpGT (imm : Nat)  -- VCC := unsigned imm > v0
  | saveExec           -- s[0:1] := EXEC, EXEC &= VCC
  | branchEmpty (skip : Nat)  -- forward displacement in dwords
  | args               -- s[0:3] from kernarg at s[4:5], offset 0
  | shl (imm : Nat)    -- v0 <<= imm
  | waitScalar
  | load               -- v1 from s[0:1] + v0
  | waitVector
  | store              -- v1 to s[2:3] + v0
  | halt
  | nop
  deriving DecidableEq, Repr

def Instr.width : Instr → Nat
  | .args | .load | .store => 2
  | _ => 1

def decode : List Nat → Option (List Instr)
  | [] => some []
  | w :: rest => do
    if w == 0xc00a0002 || w == 0xdc508000 || w == 0xdc708000 then
      let h :: tail := rest | none
      let op ← if w == 0xc00a0002 && h == 0 then some Instr.args
               else if w == 0xdc508000 && h == 0x01000000 then some Instr.load
               else if w == 0xdc708000 && h == 0x00020100 then some Instr.store
               else none
      return op :: (← decode tail)
    let op ←
      if 0x7d980080 ≤ w ∧ w ≤ 0x7d9800c0 then some (Instr.cmpGT (w - 0x7d980080))
      else if 0xb0000000 ≤ w ∧ w < 0xb0008000 then some (.movK (w - 0xb0000000))
      else if w == 0x7d980000 then some .cmpS0
      else if w == 0xbe80206a then some Instr.saveExec
      else if 0xbf880000 ≤ w ∧ w < 0xbf888000 then some (.branchEmpty (w - 0xbf880000))
      else if 0x24000080 ≤ w ∧ w < 0x240000a0 then some (.shl (w - 0x24000080))
      else if w == 0xbf8cc07f then some .waitScalar
      else if w == 0xbf8c0f70 then some .waitVector
      else if w == 0xbf810000 then some .halt
      else if w == 0xbf800000 then some .nop
      else none
    return op :: (← decode rest)

end Hcu.Gfx938
