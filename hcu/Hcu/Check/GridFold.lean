import Hcu.Check.GridRegs

namespace Hcu.Contiguous.GridFold
open Attention Raw Port

-- Local effect on one accumulator component. Determine whether the
-- instruction writes this component by decoding the destination group.
-- Consecutive groups of sixteen products are numbered in physical order.
def update (r : Nat) : Op → Option Nat
  | .use g h j => if r / 4 = j % 32 then some (4*g+2*h+j/32) else none
  | _ => none

def part (r i : Nat) : Nat :=
  if i ≤ 17+r/4 then 0
  else if i ≤ 49+r/4 then 1
  else if i ≤ 102+r/4 then 2
  else if i ≤ 134+r/4 then 3
  else 4

def count (r q : Nat) := 4*((q-5)/167) + part r ((q-5)%167)

def Progress (r q : Nat) :=
  match update r (event q) with
  | some k => count r q = k ∧ count r (q+1) = k+1
  | none => count r (q+1) = count r q

variable {r n g i : Nat}

set_option maxHeartbeats 1200000 in
theorem inside (hr : r < 128) (hi : i < 167) (g : Nat) :
    (match update r (cycle g i) with
    | some k => 4*g + part r i = k ∧ 4*g + part r (i+1) = k+1
    | none => part r (i+1) = part r i) := by
  split <;> rename_i h <;> unfold cycle at h
  all_goals repeat' split at h
  all_goals simp only [update] at h
  all_goals try split at h
  all_goals try contradiction
  all_goals try simp only [Option.some.injEq] at h
  all_goals unfold part
  all_goals repeat' first | omega | split

theorem progress (hr : r < 128) (q : Nat) : Progress r q := by
  by_cases small : q < 5
  · have nop : update r (event q) = none := by
      unfold event
      split
      · rfl
      split
      · rfl
      omega
    simp only [Progress,nop,count,show q+1-5=0 by omega,show q-5=0 by omega]
  let g := (q-5)/167
  let i := (q-5)%167
  have cur : count r q = 4*g + part r i := rfl
  have next : count r (q+1) = 4*g + part r (i+1) := by
    have align : q = 5+167*g+i := by unfold g i; omega
    have h : i < 167 := by unfold i; omega
    unfold count
    by_cases last : i = 166
    · rw [show (q+1-5)/167 = g+1 by omega,show (q+1-5)%167 = 0 by omega]
      unfold part
      repeat' first | omega | split
    rw [show (q+1-5)/167 = g by omega,show (q+1-5)%167 = i+1 by omega]
  have step := inside hr (by unfold i; omega : i < 167) g
  unfold Progress
  rw [cur,next,show event q = cycle g i by
    unfold event
    split
    · omega
    split
    · omega
    rfl]
  cases op : update r (cycle g i) <;> rw [op] at step
  · exact congrArg (4*g+·) step
  exact step

theorem endCount (n r : Nat) : count r (size n) = 4*n := by
  simp [count,size,part]

variable {α : Type} {initial final : α} {step : Nat → α → α → Prop}

def Run (r n : Nat) (step : Nat → α → α → Prop) (initial final : α) :=
  ∃ v : Nat → α, v 0 = initial ∧ v (size n) = final ∧
    ∀ q, q < size n →
      match update r (event q) with
      | some k => step k (v q) (v (q+1))
      | none => v (q+1) = v q

def Chain (k : Nat) (step : Nat → α → α → Prop) (initial final : α) :=
  ∃ v : Nat → α, v 0 = initial ∧ v k = final ∧ ∀ i, i < k → step i (v i) (v (i+1))

theorem extend {x y : α} (path : Chain n step initial x) (more : step n x y) :
    Chain (n+1) step initial y := by
  obtain ⟨v,start,rfl,h⟩ := path
  refine ⟨fun i => if i ≤ n then v i else y,by simp [start],by simp [show ¬n+1 ≤ n by omega],?_⟩
  intro k hk
  dsimp only
  by_cases atN : k = n
  · subst k; simpa [show ¬n+1 ≤ n by omega] using more
  rw [ite_eq_left (by omega : k ≤ n),ite_eq_left (by omega : k+1 ≤ n)]
  exact h k (by omega)

theorem chain (hr : r < 128) (path : Run r n step initial final) :
    Chain (4*n) step initial final := by
  obtain ⟨v,base,rfl,next⟩ := path
  suffices all : ∀ q, q ≤ size n → Chain (count r q) step initial (v q) by
    simpa only [endCount] using all (size n) (by omega)
  intro q
  induction q with
  | zero =>
    intro _
    have h : count r 0 = 0 := by simp [count,part]
    rw [h]
    exact ⟨v,base,rfl,by intros; omega⟩
  | succ q ih =>
    intro bound
    have path := ih (by omega)
    have h := next q (by omega)
    have changeAt := progress hr q
    unfold Progress at changeAt
    cases op : update r (event q) <;> rw [op] at h changeAt
    · rw [show count r (q+1) = _ from changeAt,show v (q+1) = _ from h]
      exact path
    change count r q = _ ∧ count r (q+1) = _ at changeAt
    rw [changeAt.2]
    rw [changeAt.1] at path
    exact extend path h

theorem run (hr : r < 128) (path : Chain (4*n) step initial final) :
    Run r n step initial final := by
  obtain ⟨v,base,last,next⟩ := path
  refine ⟨fun q => v (count r q),by simpa [count,part],by simpa [endCount],?_⟩
  intro q hq
  have changeAt := progress hr q
  have le : count r (q+1) ≤ 4*n := by
    by_cases low : q < 5
    · simp [count,part,show q+1-5=0 by omega]
    by_cases lastQ : q+1 = size n
    · rw [lastQ,endCount]; exact Nat.le_refl _
    have bound : part r ((q+1-5)%167) ≤ 4 := by unfold part; repeat' first | omega | split
    unfold count
    unfold size at hq lastQ
    omega
  unfold Progress at changeAt
  cases op : update r (event q) <;> rw [op] at changeAt
  · exact congrArg v changeAt
  change count r q = _ ∧ count r (q+1) = _ at changeAt
  dsimp only
  rw [changeAt.1,changeAt.2]
  exact next _ (by omega)

theorem equivalent (hr : r < 128) :
    Run r n step initial final ↔ Chain (4*n) step initial final := ⟨chain hr,run hr⟩

-- The K16 step number consumed by the arithmetic model is the one
-- selected by the actual event delivering this physical product.
theorem input {x : GridLDS.Use} (hx : GridLDS.InRange n x) :
    update x.r (event (GridRegs.macAt x)) = some (x.u/16) := by
  have hr := hx.2.1
  rw [(GridRegs.ready hx).1]
  have eq : x.r/4 = GridRegs.slot x%32 := by unfold GridRegs.slot; omega
  simp only [update,ite_eq_left eq]
  congr 1
  unfold GridRegs.slot GridLDS.half
  omega

def Audited (c : Code) (n : Nat) :=
  GridRegs.Bound c n ∧
  (∀ x, GridLDS.InRange n x →
    update x.r (event (GridRegs.macAt x)) = some (x.u/16)) ∧
  ∀ r, r < 128 → ∀ (β : Type) (rule : Nat → β → β → Prop) seed last,
    Run r n rule seed last ↔ Chain (4*n) rule seed last

theorem audit {c} (ok : Checked c n) : Audited c n :=
  ⟨GridRegs.certify ok,fun _ => input,fun _ hr _ _ _ _ => equivalent hr⟩

#print axioms audit
#print axioms equivalent
end Hcu.Contiguous.GridFold
