import Hcu.Check.History

/-! Finite score support of the online maximum. Each lane contributes
sixteen scores per block. Channels index the XOR of source and receiver
lane, divided by sixteen. Max is idempotent on finite ordered scores. -/
namespace Hcu.Attention.RowMax
open History

structure Support where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Inhabited, DecidableEq, Repr

def merge (x y : Support) : Support :=
  ⟨x.a ||| y.a, x.b ||| y.b, x.c ||| y.c, x.d ||| y.d⟩

def swap (x : Support) (high : Bool) : Support :=
  if high then ⟨x.c,x.d,x.a,x.b⟩ else ⟨x.b,x.a,x.d,x.c⟩

def first : Support := ⟨65535,65535,65535,65535⟩
def both : Support := ⟨4294967295,4294967295,4294967295,4294967295⟩

def chain (second : Bool) (j : Nat) : History.Chain :=
  let base := if second then 518 else 291
  let r := (if second then [33,37,63,71] else [12,16,24,32])[j]!
  [.mac (base+2*j) 4 r,.mac (base+7+j) 6 (r+2),
   .mac (base+18+2*j) 8 r,.mac (base+25+j) 10 (r+2)]

def one (h : History.Chain) (slot : Nat) : Option Support := do
  guard (slot < 4)
  for i in [:8] do
    if h = chain (i ≥ 4) (i%4) then return ⟨1 <<< (4*i+slot),0,0,0⟩
  none

def get (x : Support) : Nat → Nat
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d

def peer (lane i : Nat) := lane ^^^ (16*i)

def includes (s : Support) (lane source slot : Nat) :=
  ∃ i, i < 4 ∧ peer lane i = source ∧ (get s i).testBit slot = true

theorem union_iff (s t : Support) (l p j : Nat) :
    includes (merge s t) l p j ↔ includes s l p j ∨ includes t l p j := by
  have step (i : Nat) : get (merge s t) i = get s i ||| get t i := by
    match i with
    | 0 | 1 | 2 | _+3 => rfl
  simp only [includes,step,Nat.testBit_or,Bool.or_eq_true]
  grind

theorem peers (lane i : Nat) (l : lane < 64) (h : i < 4) :
    peer lane i < 64 ∧ peer lane i % 16 = lane % 16 ∧
    (peer lane i ^^^ 32) = peer lane (i ^^^ 2) ∧
    (peer lane i ^^^ 16) = peer lane (i ^^^ 1) := by
  have all : ∀ u : Fin 64, ∀ j : Fin 4,
      peer u j < 64 ∧ peer u j % 16 = u.val % 16 ∧
      (peer u j ^^^ 32) = peer u (j.val ^^^ 2) ∧
      (peer u j ^^^ 16) = peer u (j.val ^^^ 1) := by decide +kernel
  exact all ⟨lane,l⟩ ⟨i,h⟩

theorem swap_iff (s : Support) (high : Bool) (lane p j : Nat) (h : lane < 64) :
    includes (swap s high) lane p j ↔
    includes s (lane ^^^ (if high then 32 else 16)) p j := by
  have expand (x : Support) (u : Nat) :
      includes x u p j ↔
      (peer u 0 = p ∧ x.a.testBit j = true) ∨
      (peer u 1 = p ∧ x.b.testBit j = true) ∨
      (peer u 2 = p ∧ x.c.testBit j = true) ∨
      (peer u 3 = p ∧ x.d.testBit j = true) := by
    constructor
    · rintro ⟨i,b,e,t⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · exact .inl ⟨e,t⟩
      · exact .inr (.inl ⟨e,t⟩)
      · exact .inr (.inr (.inl ⟨e,t⟩))
      · exact .inr (.inr (.inr ⟨e,t⟩))
    · rintro (u|u|u|u)
      · exact ⟨0,by decide,u⟩
      · exact ⟨1,by decide,u⟩
      · exact ⟨2,by decide,u⟩
      · exact ⟨3,by decide,u⟩
  have e : ∀ u : Fin 64, ∀ b : Bool, ∀ i : Fin 4,
      peer (u.val ^^^ (if b then 32 else 16)) i =
        peer u (i.val ^^^ (if b then 2 else 1)) := by decide +kernel
  rw [expand,expand]
  have e' (i : Nat) (hi : i < 4) :
      peer (lane ^^^ (if high then 32 else 16)) i =
        peer lane (i ^^^ (if high then 2 else 1)) := e ⟨lane,h⟩ high ⟨i,hi⟩
  rw [e' 0 (by decide),e' 1 (by decide),e' 2 (by decide),e' 3 (by decide)]
  cases high <;> simp [swap,or_comm,or_assoc,or_left_comm]

theorem coverage (lane p j : Nat) (l : lane < 64) (hp : p < 64) :
    (includes first lane p j ↔ p%16 = lane%16 ∧ j < 16) ∧
    (includes both lane p j ↔ p%16 = lane%16 ∧ j < 32) := by
  have back : ∀ u v : Fin 64, v.val%16 = u.val%16 →
      (u.val ^^^ v.val)/16 < 4 ∧ peer u ((u.val ^^^ v.val)/16) = v.val := by
    decide +kernel
  have eq (s : Support) (n : Nat) (same : ∀ i, get s i = 2^n-1) :
      includes s lane p j ↔ p%16 = lane%16 ∧ j < n := by
    simp only [includes,same,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,rfl,hj⟩
      exact ⟨(peers lane i l hi).2.1,hj⟩
    · rintro ⟨e,hj⟩
      obtain ⟨a,b⟩ := back ⟨lane,l⟩ ⟨p,hp⟩ e
      exact ⟨_,a,b,hj⟩
  exact ⟨eq first 16 (by intro i; unfold get; split <;> rfl),
    eq both 32 (by intro i; unfold get; split <;> rfl)⟩

-- The first 16 partial sums of exp2 are shifted into slots 32..47
-- when multiplied by the online correction. The other 16 stay at
-- 16..31. Addition, unlike maximum, must reject duplicate sources.
def total : Support := ⟨0xffffffff0000,0xffffffff0000,0xffffffff0000,0xffffffff0000⟩

def disjoint (s t : Support) : Bool :=
  (List.range 4).all fun i => get s i &&& get t i == 0

theorem noDuplicate {s t} (ok : disjoint s t = true)
    (lane p j : Nat) (l : lane < 64) (h : includes s lane p j) :
    ¬ includes t lane p j := by
  obtain ⟨i,a,rfl,b⟩ := h
  rintro ⟨k,c,e,d⟩
  have same : ∀ u : Fin 64, ∀ i k : Fin 4,
      peer u k = peer u i → k.val = i.val := by decide +kernel
  have : k = i := same ⟨lane,l⟩ ⟨i,a⟩ ⟨k,c⟩ e
  subst k
  simp only [disjoint,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  have z := congrArg (fun n : Nat => n.testBit j) (ok i a)
  simp [Nat.testBit_and,b,d] at z

theorem total_iff (lane p j : Nat) :
    includes total lane p j ↔ ∃ i, i < 4 ∧ peer lane i = p ∧ 16 ≤ j ∧ j < 48 := by
  have same (i : Nat) : get total i = (2^32-1) <<< 16 := by
    unfold get; split <;> rfl
  simp only [includes,same,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  simp only [show j-16 < 32 ↔ j < 48 by omega]

end Hcu.Attention.RowMax
