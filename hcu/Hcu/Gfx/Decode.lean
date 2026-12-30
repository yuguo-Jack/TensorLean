import Std

/-! The word PC is relative to the ELF symbol, not the start of .text.
    Operands 0..127 are scalar registers, 128..255 are inline constants
    or literals, 256..511 are VGPRs. Only the two measured masked programs'
    encoding subset is admitted. No operand text is an execution input. -/
namespace Hcu.Gfx

inductive Kind where
  | hole | halt | barrier | nop | jump | vm | lg
  | scalar | unary | compare | immediate | sload
  | vector | mmac | globalA | globalD | directA | packedB | dsWrite | dsRead
  deriving Inhabited, BEq, DecidableEq, Repr

structure Ins where
  kind : Kind
  op : Nat := 0
  dst : Nat := 0
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  extra : Nat := 0
  lit : Nat := 0
  size : Nat := 1
  deriving Inhabited, BEq, Repr

abbrev Code := Array Ins

def decode (w y : Nat) : Option Ins := do
  guard (w < 2^32)
  let hi := w / 65536
  let lo := w % 65536
  let tag := w / 2^23
  let d := hi % 128
  let a := w % 256
  let b := lo / 256
  let i := y % 256
  let j := y / 256 % 256
  let k := y / 65536 % 256
  let l := y / 2^24
  if hi == 0xbf81 && lo == 0 then return {kind := .halt}
  if w == 0xbf8a0000 then return {kind := .barrier}
  if w == 0xbf800000 || hi == 0xbf8f && lo ≤ 1 then return {kind := .nop}
  if [0xbf82,0xbf84,0xbf85,0xbf86,0xbf87,0xbf88].contains hi then
    return {kind := .jump, op := hi, lit := lo}
  if w == 0xbf8cc07f then return {kind := .lg}
  if [0xbf8c0f70,0xbf8c0f74,0xbf8c0f78,0xbf8c0f7c].contains w then
    return {kind := .vm, lit := w%16}
  if [0xbf02,0xbf03,0xbf04,0xbf05,0xbf06,0xbf09].contains hi then
    guard (a != 255 && b != 255)
    return {kind := .compare, op := hi, a, b}
  if hi / 256 == 0xbe then
    guard ([0,1,8,32,35].contains b && hi%256 ≥ 128)
    return {kind := .unary, op := b, dst := d, a, lit := y, size := if a == 255 then 2 else 1}
  if tag == 0x160 || tag == 0x164 then
    guard (lo < 32768)
    return {kind := .immediate, op := tag, dst := d, lit := lo}
  if [0x100,0x102,0x103,0x104,0x106,0x108,0x10a,0x10b,0x10d,0x10e,0x10f,
      0x110,0x111,0x113,0x11c,0x11d,0x11e,0x120,0x124,0x12c,0x12d].contains tag then
    guard (a != 255 || b != 255)
    return {kind := .scalar, op := tag, dst := d, a, b, lit := y,
            size := if a == 255 || b == 255 then 2 else 1}
  if [0xc002,0xc00a,0xc00e].contains hi then
    guard (lo < 8192 && y < 2^20)
    return {kind := .sload, op := if hi == 0xc002 then 1 else if hi == 0xc00a then 4 else 8,
            dst := lo/64, a := 2*(lo%64), lit := y, size := 2}
  if w == 0xdc5c8000 && k == 127 && j == 0 then
    return {kind := .globalA, dst := l, a := i, size := 2}
  if (w == 0xdc7c8000 || w == 0xdc7c8100) && k == 127 && l == 0 then
    return {kind := .globalD, dst := j, a := i, lit := w%4096, size := 2}
  if hi == 0xd9be && lo%4096 == 0 && lo < 16384 && y < 65536 then
    return {kind := .dsWrite, dst := j, a := i, lit := lo, size := 2}
  if w == 0xd9fe0000 && j == 0 && k == 0 then
    return {kind := .dsRead, dst := l, a := i, size := 2}
  if w == 0xe05d1000 || w == 0xe05c1000 then
    let direct := hi == 0xe05d
    guard (l == 128 && k < 32 && (!direct || j == 0))
    return {kind := if direct then .directA else .packedB, dst := j, a := i, b := k*4, size := 2}
  if hi == 0xffd4 || (hi ≥ 0xd000 && hi < 0xd300) then
    let x := y%512
    let z := y/512%512
    let t := y/262144%512
    guard (y < 2^27 && x != 255 && z != 255 && t != 255)
    if hi == 0xffd4 then
      guard (b == 0 && x ≥ 256 && z ≥ 256 && t == 256+a)
      return {kind := .mmac,dst := a,a := x-256,b := z-256,size := 2}
    guard ([0xd0c4,0xd0cc,0xd100,0xd119,0xd11c,0xd1c8,0xd1e8,0xd1e9,0xd1ed,
            0xd1fd,0xd1fe,0xd1ff,0xd200,0xd202,0xd285,0xd28f].contains hi)
    let carry := [0xd119,0xd11c,0xd1e8,0xd1e9].contains hi
    guard ((if carry then b < 128 else b = 0) &&
      (![0xd0c4,0xd0cc,0xd119,0xd285,0xd28f].contains hi || t == 0))
    return {kind := .vector, op := hi, dst := a, a := x, b := z,c := t,extra := b,size := 2}
  let v := w / 2^25
  let x := w%512
  let z := w/512%256
  let dst := w/2^17%256
  let size := if x == 255 then 2 else 1
  if v == 0x3f then
    guard ([1,2,6,7,0x23,0x38].contains z)
    return {kind := .vector,op := 0x10000+z,dst,a := x,lit := y,size}
  if v == 0x3e then
    guard (dst == 0xc4)
    return {kind := .vector,op := 0xd0c4,dst := 106,a := x,b := 256+z,lit := y,size}
  guard ([5,0x10,0x11,0x12,0x13,0x14,0x19,0x1c,0x34,0x36].contains v)
  let op := if v == 0x19 then 0xd119 else if v == 0x1c then 0xd11c else v
  return {kind := .vector,op,dst,a := x,b := 256+z,c := if v == 0x1c then 106 else 0,
          extra := 106,lit := y,size}

def target (pc imm : Nat) : Option Nat := do
  let v := pc+1+imm
  if imm < 32768 then return v
  guard (65536 ≤ v)
  return v-65536

def entry (code : Code) (pc : Nat) : Bool :=
  match code[pc]? with
  | some ins => ins.kind != .hole
  | none => false

def edges (code : Code) (pc : Nat) (ins : Ins) : Bool :=
  ins.kind == .hole ||
    ((if ins.kind == .jump then (target pc ins.lit).any (entry code) else true) &&
      (ins.kind == .halt || (ins.kind == .jump && ins.op == 0xbf82) || entry code (pc+ins.size)))

def parse (ws : Array Nat) : Except String Code := do
  let mut out : Code := #[]
  for pc in [:ws.size] do
    if pc < out.size then continue
    let some ins := decode ws[pc]! (ws[pc+1]?.getD 0)
      | throw s!"instruction at word {pc} ({ws[pc]!})"
    out := out.push ins
    if ins.size == 2 then
      unless pc+1 < ws.size && ws[pc+1]! < 2^32 do throw s!"truncated operand at {pc}"
      out := out.push {kind := .hole}
  unless entry out 0 do throw "empty program"
  for pc in [:out.size] do
    unless edges out pc out[pc]! do throw s!"invalid control edge from {pc}"
  return out

-- Independent kernel-reduced stream check. List recursion avoids the
-- quadratic sequence of array updates in kernel reduction of 'parse'.
def stream : Nat → List Nat → Bool
  | 0, [] => true
  | n+1, w::rest =>
    match decode w (rest.headD 0) with
    | none => false
    | some ins =>
      if ins.size == 1 then stream n rest else
      match rest with
      | [] => false
      | y::tail => ins.size == 2 && y < 2^32 && stream n tail
  | _, _ => false

inductive Parsed : Nat → List Nat → Prop where
  | nil : Parsed 0 []
  | one {n w tail i} (dec : decode w (tail.headD 0) = some i) (size : i.size = 1)
      (rest : Parsed n tail) : Parsed (n+1) (w::tail)
  | two {n w y tail i} (dec : decode w y = some i) (size : i.size = 2)
      (word : y < 2^32) (rest : Parsed n tail) : Parsed (n+1) (w::y::tail)

theorem parseSound {n ws} (ok : stream n ws = true) : Parsed n ws := by
  induction n generalizing ws with
  | zero => cases ws <;> simp [stream] at ok; exact .nil
  | succ n ih =>
    cases ws with
    | nil => simp [stream] at ok
    | cons w rest =>
      rw [stream] at ok
      cases dec : decode w (rest.headD 0) with
      | none => rw [dec] at ok; contradiction
      | some i =>
        rw [dec] at ok
        by_cases h : i.size = 1
        · exact .one dec h (ih (by simpa [h] using ok))
        cases rest with
        | nil => simp [h] at ok
        | cons y tail =>
          simp [h] at ok
          exact .two dec ok.1.1 ok.1.2 (ih ok.2)

end Hcu.Gfx
