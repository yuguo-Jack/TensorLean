import Hcu.Check.MaskedMemory

/-! Recover a common barrier schedule from the observed footprint between
    barriers. LDS slot tags use 0 for absent and 1,2 for physical slots.
    Projected events are ordered only across different epochs. -/
namespace Hcu.Masked.Epoch

abbrev Phase := Nat × Nat × Nat
def slot (g : Nat) := 1 + g%2
def phase (n i : Nat) : Phase :=
  (if i=0 then 0x598 else if i=n then 0x1a4 else 0x944,
   if i=0 then 0 else slot (i-1),
   if i=n then 0 else slot i)

def accepts (n : Nat) (ps : List Phase) : Bool :=
  n > 0 && ps == (List.range (n+1)).map (phase n)

def tick (n tile g : Nat) := tile*(n+1)+g

-- A completion barrier separates consecutive logical tiles, even if the
-- last and first generation use the same physical slot.
theorem separate {n a b g h : Nat} (hg : g < n) (hh : h < n)
    (later : tick n a g < tick n b h) (same : slot g = slot h) :
    tick n a g + 1 < tick n b h := by
  unfold tick at *
  unfold slot at same
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · have := Nat.mul_le_mul_right (n+1) (show a+1 ≤ b by omega)
    rw [Nat.succ_mul] at this
    omega
  · subst b
    omega
  · have := Nat.mul_le_mul_right (n+1) (show b+1 ≤ a by omega)
    rw [Nat.succ_mul] at this
    omega

theorem access {n : Nat} {ps : List Phase} (ok : accepts n ps = true)
    (g : Nat) (hg : g < n) :
    ps[g]?.map (fun x => x.2.2) = some (slot g) ∧
    ps[g+1]?.map (fun x => x.2.1) = some (slot g) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.2]
  simp [show g < n+1 by omega, show g+1 < n+1 by omega,
        phase, Nat.ne_of_lt hg]

-- Any producer of this same vector before the read is no newer than
-- the intended producer. A producer in the read epoch is also excluded.
def Safe (n : Nat) (ps : List Phase) : Prop :=
  accepts n ps = true ∧
  ∀ a g, g < n →
    ps[g]?.map (fun x => x.2.2) = some (slot g) ∧
    ps[g+1]?.map (fun x => x.2.1) = some (slot g) ∧
    ∀ b h r k u t, h < n → r < 64 → k < 128 → u < 64 → t < 128 →
      Memory.readA g r k = Memory.readA h u t →
      tick n b h ≤ tick n a g ∨ tick n a g + 1 < tick n b h

theorem certify {n : Nat} {ps : List Phase} (ok : accepts n ps = true) : Safe n ps := by
  refine ⟨ok,fun a g hg => ⟨(access ok g hg).1,(access ok g hg).2,?_⟩⟩
  intro b h r k u t hh hr hk hu ht eq
  have same := ((Memory.sameVector hr hu hk ht).mp eq).1
  by_cases prior : tick n b h ≤ tick n a g
  · exact Or.inl prior
  · exact Or.inr (separate hg hh (Nat.lt_of_not_ge prior) (by unfold slot; rw [same]))

-- Check the projected word stream itself, including the final tile fence
-- outside the K-loop, and expose every premise of the underlying slice.
def fences (ws : List Nat) : Bool :=
  ws[0x1a4/4]? == some 0xbf8a0000 &&
  ws[0x594/4]? == some 0xbf8c0f70 && ws[0x598/4]? == some 0xbf8a0000 &&
  ws[0x940/4]? == some 0xbf8c0f70 && ws[0x944/4]? == some 0xbf8a0000

def Launch (s : Grid.Shape) (ts : List Grid.Tile) (ps : List Phase) : Prop :=
  Memory.Safe s ts ∧ Safe s.depth ps

theorem launch {s : Grid.Shape} {ts : List Grid.Tile} {ps : List Phase}
    (grid : Grid.gridOK s ts = true) (width : 256*s.panels = 256 ∨ 256*s.panels = 512)
    (ok : accepts s.depth ps = true) : Launch s ts ps :=
  ⟨Memory.certify grid (width.imp_right Or.inl),certify ok⟩

-- Connect the source and prefetch register recurrence to the measured
-- physical slots, rather than assuming a ping-pong schedule.
def Linked (ws : List Nat) (s : Grid.Shape) (ts : List Grid.Tile) (ps : List Phase) : Prop :=
  Launch s ts ps ∧ ∀ g, g < s.depth →
    Loop.Control ws 128 s.depth g ∧
    ps[g+1]?.map (fun x => x.2.1) = some (1+(Loop.header 128 g).src) ∧
    (g+1 < s.depth → ps[g+1]?.map (fun x => x.2.2) = some (1+(Loop.header 128 g).dst))

theorem link {ws : List Nat} {ins : List (List Nat)}
    {s : Grid.Shape} {ts : List Grid.Tile} {ps : List Phase}
    (code : Loop.Certified ws ins) (proof : Launch s ts ps) :
    Linked ws s ts ps := by
  have h := proof.1.1.1
  simp only [Grid.gridOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have size : 128*s.depth < 2^31 := by omega
  obtain ⟨_,step,_,rfl,_,ctrl,_⟩ := code
  refine ⟨proof,?_⟩
  intro g hg
  refine ⟨ctrl _ _ size hg,?_⟩
  rw [Loop.recurrence g (by omega)]
  exact ⟨(access proof.2.1 g hg).2,fun next => (access proof.2.1 (g+1) next).1⟩

end Hcu.Masked.Epoch
