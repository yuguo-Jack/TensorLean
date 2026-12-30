import Hcu.Check.Synchrony

/-! Closed instruction inventory for the three scale kernels. Operate
on symbol bytes, not mnemonic strings. Accept only a forward CFG and
scalar-width global tensor operations. Wait completion is assumed. -/
namespace Hcu.Layout.ISA
open Hcu.Attention

def words (w : Nat) : Option Nat := do
  guard (w < Raw.radix)
  let op := w/2^25
  let hi := w/65536
  let tag := w/2^23
  if op < 64 then
    guard ([0,5,16,18,22,25,26,27,28,29,30,52,53,54,62,63].contains op)
    if op == 63 then guard ([1,6,7,28,34,35].contains (w/512%256))
    if op == 62 then guard ([0xca,0xcb,0xcd,0xce,0xe9,0xec,0xed].contains (w/2^17%256))
    guard (w%512 != 249 && w%512 != 250)
    return if w%512 == 255 then 2 else 1
  if tag == 0x17f then
    guard ([0xbf80,0xbf88,0xbf8c].contains hi || w == 0xbf810000)
    return 1
  if tag == 0x17d then
    guard ([0,32,33,35].contains (w/256%256))
    return if w%256 == 255 then 2 else 1
  if tag < 0x180 then
    guard ([0x100,0x101,0x102,0x103,0x104,0x105,0x10c,0x10f,0x111,0x11f,0x124,0x12c].contains tag)
    return if w%256 == 255 || w/256%256 == 255 then 2 else 1
  guard ([0xc002,0xc00a,0xd0ca,0xd0cb,0xd0cd,0xd100,0xd1c8,0xd1ce,0xd1e8,0xd1ff,
          0xd201,0xd285,0xd286,0xd28f].contains hi ||
          ([0xdc508,0xdc708].contains (w/4096) && w%4 == 0))
  return 2

def decode (ws : Array Nat) : Option Raw.Code := do
  let mut pc := 0
  let mut c := #[]
  for _ in [:ws.size] do
    if pc == ws.size then break
    let w ← ws[pc]?
    let n ← words w
    if n == 2 then
      let y ← ws[pc+1]?
      guard (y < Raw.radix)
      if w/256^3 == 0xdc then guard (y/65536%256 == 0x7f)
      c := c.push (Raw.two w y)
    else c := c.push w
    pc := pc+n
  guard (pc == ws.size)
  return c

def forward (g : Sync.Graph) (i : Nat) : Bool :=
  match g[i]? with
  | some .halt => i+1 == g.size
  | some (.edge l r) => i < l && i < r && l < g.size && r < g.size
  | _ => false

def run (g : Sync.Graph) (branch : Nat → Bool) : Nat → Nat → Option Nat
  | 0,_ => none
  | n+1,i =>
    match g[i]? with
    | some .halt => some i
    | some (.edge l r) => run g branch n (if branch i then r else l)
    | _ => none

theorem terminates {g : Sync.Graph} (ok : ∀ i < g.size, forward g i = true)
    (branch) (n i) (live : i < g.size) (fuel : g.size ≤ i+n) :
    run g branch n i = some (g.size-1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have h := ok i live
    rw [run]
    cases e : g[i]? with
    | none => simp [forward,e] at h
    | some node =>
      cases node with
      | halt =>
        simp [forward,e] at h
        exact congrArg some (by omega : i = g.size-1)
      | barrier j => simp [forward,e] at h
      | edge l r =>
        simp [forward,e] at h
        apply ih <;> split <;> omega

def sites (c : Raw.Code) (op : Nat) :=
  (List.range c.size).filter (fun i => Raw.fst c i/4096 == op)

def check (ws : Array Nat) (loads : Nat) : Bool :=
  match decode ws with
  | none => false
  | some c =>
    match Sync.graph c with
    | none => false
    | some g => 0 < g.size && (List.range g.size).all (forward g) &&
      (sites c 0xdc508).length == loads && (sites c 0xdc708).length == 1

def Verified (ws : Array Nat) (loads : Nat) : Prop :=
  ∃ c g, decode ws = some c ∧ Sync.graph c = some g ∧
    (sites c 0xdc508).length = loads ∧ (sites c 0xdc708).length = 1 ∧
    (∀ i < g.size, forward g i = true) ∧
    ∀ branch, run g branch g.size 0 = some (g.size-1)

theorem certify {ws loads} (ok : check ws loads = true) : Verified ws loads := by
  unfold check at ok
  cases h : decode ws with
  | none => simp [h] at ok
  | some c =>
    cases e : Sync.graph c with
    | none => simp [h,e] at ok
    | some g =>
      simp only [h,e,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
        List.all_eq_true,List.mem_range] at ok
      obtain ⟨⟨⟨live,good⟩,reads⟩,writes⟩ := ok
      exact ⟨c,g,h,e,reads,writes,good,fun branch => terminates good branch _ _ live (by omega)⟩

end Hcu.Layout.ISA
