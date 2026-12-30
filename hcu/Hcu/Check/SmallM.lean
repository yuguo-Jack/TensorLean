import Hcu.Check.Epoch
import Hcu.Check.SmallDot

/-! The other launch selected by the public dispatch header. Unlike
    prefetch it drains VM after every group of four B vectors, then
    overlaps the following four with the current group of 32 MMACs. -/
namespace Hcu.Masked.SmallM
open Hcu.Reduction Hcu.PingPong

def b (q : Nat) := if q%8 = 0 then 65 else 111 + 4*(q%8)
def a (j : Nat) := if j < 96 then 143 else 65

def operands (j : Nat) :=
  256 + a j + 2*(j%2) + 512*(256 + b (request j) + 2*(j%2)) +
    262144*(256 + accum j)

-- Address temporaries outside the current fragments, or before the
-- destination of the next group is filled. Each vector spans four VGPRs.
def free (s : Score) (d : Nat) : Bool :=
  d == 69 || d == 147 ||
  (d == 143 && s.reads*8 == s.mmacs) ||
  (s.mmacs == 0 && s.loads < 8 && d ≥ b s.loads && d ≤ 139) ||
  (s.mmacs == 32 && s.loads < 12 && d ≥ b s.loads && d ≤ 123) ||
  (s.mmacs == 64 && s.loads < 16 && d ≥ b s.loads && d ≤ 139) ||
  (s.mmacs == 96 && s.reads == 12 && (d == 65 || d == 115 || d == 116))

def step (s : Score) (ins : List Nat) : Option Score := do
  let j := s.mmacs
  match ins with
  | [0xe05c1000,h] =>
    guard (s.loads < 16 && j == 32*(s.waits-1) && s.loads/4 == s.waits &&
      h/256 == 0x800900 + b s.loads)
    return {s with loads := s.loads+1}
  | [0xbf8c0f70] =>
    guard (s.loads == 4*(s.waits+1) && j == 32*s.waits && s.waits < 4)
    return {s with waits := s.waits+1}
  | [0xd9fe0000,h] =>
    guard (j < 128 && s.waits == j/32+1 && j == 8*s.reads && h/256 == 65536*a j)
    return {s with reads := s.reads+1, ready := false}
  | [0xbf8cc07f] =>
    guard (s.reads*8 == j+8 && !s.ready)
    return {s with ready := true}
  | [w] =>
    guard ([0x8e0d8e4a,0x810d800d,0x8e0d8147,0x810c0d0c,0x810c470c,0xbf800000].contains w ||
      (w/2^25 == 0x34 && w%512 < 128 && free s (w/2^17%256)))
    return s
  | [w,h] =>
    if w/256 == 0xffd400 then
      guard (s.ready && j < 128 && s.reads == j/8+1 && s.waits == j/32+1 &&
        w == 0xffd40000 + accum j && h == operands j)
      return {s with mmacs := j+1}
    guard ((w/2^25 == 0x34 && w%512 == 255 && free s (w/2^17%256)) ||
      (w/256 == 0xd20000 && free s (w%256)) ||
      (w == 0xd1ff0045 && h == 0x0036c963))
    return s
  | _ => none

def codeOK (ws : List Nat) (ins : List (List Nat)) : Bool :=
  (ws.drop (0xb8c/4)).take ((0x11f4-0xb8c)/4) == ins.flatten &&
  ins.foldlM step ({} : Score) == some terminal &&
  slice ws 0x1b0 [0xbf8a0000] &&
  slice ws 0x56c [0xbf8c0f70,0xbf8a0000] &&
  slice ws 0x7c8 [0xbec60081] &&
  slice ws 0x808 [0xbecb0080,0xb0490080] &&
  slice ws 0x820 [0xbeca0080,0xbecc0080] &&
  branch ws 0x924 0xbf82 true == some 0x998 &&
  slice ws 0x928 [0xbf8c0f70,0xbf8a0000] &&
  slice ws 0x974 [0x81ca4a81,0x81c64681] &&
  slice ws 0x980 [0x8130ff49,128,0x814b484b,0xbecc0049,0xbec90030] &&
  branch ws 0x994 0xbf88 false == some 0x998 &&
  slice ws 0x998 [0xbf041b49,0x85b080c1,0xbf031b49] &&
  slice ws 0x9b0 [0x8e0c8e46,0x814d800c] &&
  slice ws 0xb70 [0x8f0c854c] && slice ws 0xbfc [0x8e0d8e4a] &&
  slice ws 0x11f4 [0xbf8f0000,0x89ea307e] &&
  slice ws 0x1d68 [0xbf810000] &&
  branch ws 0x9a4 0xbf85 true == some 0xb6c &&
  branch ws 0x9a4 0xbf85 false == some 0x9a8 &&
  branch ws 0x11fc 0xbf86 true == some 0x928 &&
  branch ws 0x11fc 0xbf86 false == some 0x1200

def Control (ws : List Nat) (n : Nat) : Prop :=
  ∀ g, g < n → Loop.Invariant 128 n g ∧
    let more := decide ((Loop.header 128 g).look < 128*n)
    branch ws 0x9a4 0xbf85 (!more) = some (if g+1 < n then 0x9a8 else 0xb6c) ∧
    branch ws 0x11fc 0xbf86 more = some (if g+1 < n then 0x928 else 0x1200)

theorem control {ws : List Nat} {ins : List (List Nat)}
    (ok : codeOK ws ins = true) (n : Nat) (hn : 128*n < 2^31) : Control ws n := by
  simp only [codeOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩ := ok
  intro g h
  refine ⟨Loop.inv n g hn h,?_⟩
  dsimp only
  rw [Loop.recurrence g (by omega)]
  dsimp only
  by_cases more : g+1 < n
  · rw [decide_eq_true (by omega : 128*(g+1)<128*n),ite_eq_left more,ite_eq_left more]
    exact ⟨b,c⟩
  · rw [decide_eq_false (by omega : ¬128*(g+1)<128*n),ite_eq_right more,ite_eq_right more]
    exact ⟨a,d⟩

-- Match barrier roles only. Keep the actual instruction PC in the certificate.
def normalize (p : Epoch.Phase) : Epoch.Phase :=
  (if p.1 = 0x570 then 0x598 else if p.1 = 0x92c then 0x944 else
    if p.1 = 0x1b0 then 0x1a4 else 0, p.2)

def selectsSmall (mode expected : Nat) := mode == 2001 || (mode == 2000 && expected ≤ 64)

theorem threshold (m : Nat) :
    (selectsSmall 2000 m = true ↔ m ≤ 64) ∧
    selectsSmall 2001 m = true ∧ selectsSmall 2002 m = false := by simp [selectsSmall]

end Hcu.Masked.SmallM
