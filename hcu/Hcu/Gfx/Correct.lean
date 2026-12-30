import Hcu.Gfx.Engine
import Hcu.Check.Writeback

namespace Hcu.Gfx
open Hcu.Masked Hcu.Masked.Grid

def location (a : Input) (e r c : Nat) := (e*a.shape.m+r)*a.n+c

def expected (a : Input) (e r c : Nat) : Packet :=
  match classify a.shape.m (valid a.shape e) r with
  | .untouched => .keep
  | .zero => .zero
  | .dot => .dots (location a e r (c/8*8)) a.k

def cell (a : Input) (m : Memory) (e r c : Nat) : Option Packet :=
  m.machineStores[location a e r (c/8*8)/8]?

-- Interpret the packet using its own source, not the target address.
-- The ideal dot is the pre-rounding meaning of the BF16 store expression.
def denote (a : Input) (x : Inputs) (e r c : Nat) : Packet → Int
  | .keep => x.old e r c
  | .zero => 0
  | .dots first n =>
    let q := first+c%8
    let f := term x (q/a.n/a.shape.m) (q/a.n%a.shape.m) (q%a.n)
    Loop.accumulate f 0 (n/128)

def complete (a : Input) (m : Memory) : Bool :=
  (List.range 2).all fun e =>
  (List.range a.shape.m).all fun r =>
  (List.range (a.n/8)).all fun c =>
    decide (cell a m e r (c*8) = some (expected a e r (c*8)))

def conforms (a : Input) (jobs : List Tile) (m : Memory) : Bool :=
  decide (m.jobs = jobs) && gridOK a.shape m.jobs &&
  (a.n == 256 || a.n == 512 || a.n == 4096) && a.k ≤ 4096 &&
  m.mmacs == jobs.length*4*a.k && m.barriers == jobs.length*(a.shape.depth+1) &&
  complete a m && Order.audit a.shape.grid m.barriers m.rounds

def check (ws : List Nat) (a : Input) (jobs : List Tile) : Bool :=
  match launch ws a with
  | .ok m => conforms a jobs m
  | .error _ => false

theorem fromPacket (a : Input) (x : Inputs) (e r c : Nat)
    (hr : r < a.shape.m) (hc : c < a.n) :
    denote a x e r c (expected a e r c) = reference a.shape x e r c := by
  unfold expected reference
  cases classify a.shape.m (valid a.shape e) r with
  | untouched | zero => rfl
  | dot =>
    have q : location a e r (c/8*8)+c%8 = (e*a.shape.m+r)*a.n+c := by
      unfold location
      rw [Nat.add_assoc,Nat.div_add_mod' c 8]
    have quot {u v d : Nat} (lt : v < d) : (u*d+v)/d = u := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < d),
        Nat.div_eq_of_lt lt,Nat.zero_add]
    have rem {u v d : Nat} (lt : v < d) : (u*d+v)%d = v := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
    simp only [denote,q,quot hc,quot hr,rem hc,rem hr,
      Input.k, Nat.mul_div_cancel_left _ (by decide : 0 < 128),Loop.prefixSum,Int.zero_add]

theorem coverage (a : Input) (m : Memory) (ok : complete a m = true)
    (e r c : Nat) (he : e < 2) (hr : r < a.shape.m) (hc : c < a.n) :
    cell a m e r c = some (expected a e r c) := by
  simp only [complete,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have hc' : c/8 < a.n/8 := by unfold Input.n at *; omega
  have h := ok e he r hr (c/8) hc'
  unfold cell expected at *
  rw [show c/8*8/8 = c/8 by omega] at h
  exact h

def Correct (ws : List Nat) (a : Input) (jobs : List Tile) : Prop :=
  ∃ m, launch ws a = .ok m ∧ scheduled ws a m ∧ m.jobs = jobs ∧
    m.mmacs = jobs.length*4*a.k ∧ m.barriers = jobs.length*(a.shape.depth+1) ∧
    Order.Safe a.shape.grid m.barriers m.rounds ∧
    Masked.Memory.Safe a.shape jobs ∧ SmallDot.Exact a.shape jobs ∧
    ∀ e r c, e < 2 → r < a.shape.m → c < a.n →
      cell a m e r c = some (expected a e r c) ∧
      ∀ x : Inputs, (cell a m e r c).map (denote a x e r c) = some (reference a.shape x e r c)

theorem certify {ws a jobs} (done : check ws a jobs = true) : Correct ws a jobs := by
  unfold check at done
  cases run : launch ws a with
  | error err => rw [run] at done; contradiction
  | ok m =>
    rw [run] at done
    simp only [conforms,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at done
    obtain ⟨⟨⟨⟨⟨⟨⟨eq,grid⟩,width⟩,bound⟩,mm⟩,bar⟩,all⟩,audit⟩ := done
    rw [eq] at grid
    have width' : a.n = 256 ∨ a.n = 512 ∨ a.n = 4096 := or_assoc.mp width
    refine ⟨m,run,allSchedules run,eq,mm,bar,Order.certify audit,Masked.Memory.certify grid width',SmallDot.exactDot grid bound,?_⟩
    intro e r c he hr hc
    have h := coverage a m all e r c he hr hc
    refine ⟨h,?_⟩
    intro x
    rw [h,Option.map_some,fromPacket a x e r c hr hc]

end Hcu.Gfx
