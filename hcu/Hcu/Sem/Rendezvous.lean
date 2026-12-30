import Std

/-! Finite work-group traces. A local instruction consumes one work token.
    A barrier can only retire simultaneously across every participating
    wave, at the same static site. No idle or speculative steps. -/
namespace Hcu.Rendezvous

abbrev Event := Nat × Bool
abbrev Trace := List Event
abbrev Group := List Trace

def barriers : Trace → List Nat
  | [] => []
  | (_,true)::xs => barriers xs
  | (pc,false)::xs => pc :: barriers xs

def cost : Group → Nat
  | [] => 0
  | w::ws => w.length + cost ws

def Aligned (s : Group) := ∃ bs, ∀ w ∈ s, barriers w = bs
def Finished (s : Group) := ∀ w ∈ s, w = []

inductive Step : Group → Group → Prop
  | work (l r : Group) (pc : Nat) (w : Trace) :
      Step (l ++ ((pc,true)::w)::r) (l ++ w::r)
  | release (pc : Nat) (tails : Group) (ne : tails ≠ []) :
      Step (tails.map (fun w => (pc,false)::w)) tails

inductive Reaches (s : Group) : Group → Prop
  | here : Reaches s s
  | more {a b} : Reaches s a → Step a b → Reaches s b

theorem append (l r) : cost (l++r) = cost l + cost r := by
  induction l with
  | nil => simp [cost]
  | cons w l ih => simp [cost,ih,Nat.add_assoc]

theorem syncCost (pc : Nat) (s : Group) :
    cost (s.map (fun w => (pc,false)::w)) = cost s + s.length := by
  induction s with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons,cost,List.length_cons,ih]; omega

theorem decreases {s t} (h : Step s t) : cost t < cost s := by
  cases h with
  | work => simp only [append,cost,List.length_cons]; omega
  | release pc tails ne =>
    rw [syncCost]
    cases t with
    | nil => contradiction
    | cons => simp

theorem preserve {s t} (h : Step s t) (a : Aligned s) : Aligned t := by
  obtain ⟨bs,same⟩ := a
  cases h with
  | work l r pc w =>
    refine ⟨bs,?_⟩
    simp only [List.mem_append,List.mem_cons] at same ⊢
    intro x hx
    rcases hx with hl|rfl|hr
    · exact same x (.inl hl)
    · exact same ((pc,true)::x) (.inr (.inl rfl))
    · exact same x (.inr (.inr hr))
  | release pc tails ne =>
    refine ⟨bs.tail,?_⟩
    intro w hw
    have h := same _ (List.mem_map_of_mem (f := fun w => (pc,false)::w) hw)
    exact congrArg List.tail h

theorem invariant {s t} (r : Reaches s t) (h : Aligned s) : Aligned t := by
  induction r with
  | here => exact h
  | more _ step ih => exact preserve step ih

def Enabled (s : Group) := ∃ t, Step s t

theorem progress {s} (h : Aligned s) : Finished s ∨ Enabled s := by
  obtain ⟨bs,same⟩ := h
  by_cases free : ∃ pc w, ((pc,true)::w) ∈ s
  · obtain ⟨pc,w,mem⟩ := free
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    rw [eq]
    exact .inr ⟨_,.work l r pc w⟩
  cases bs with
  | nil =>
    left
    intro w hw
    cases w with
    | nil => rfl
    | cons head tail =>
      obtain ⟨pc,b⟩ := head
      cases b with
      | true => exact False.elim (free ⟨pc,tail,hw⟩)
      | false => have := same _ hw; contradiction
  | cons pc bs =>
    by_cases empty : s = []
    · left; simp [Finished,empty]
    right
    have head : ∀ w ∈ s, (pc,false)::w.tail = w := by
      intro w hw
      have e := same _ hw
      cases w with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨j,b⟩ := x
        cases b with
        | true => exact False.elim (free ⟨j,xs,hw⟩)
        | false =>
          simp only [barriers,List.cons.injEq] at e
          rw [e.1]; rfl
    have eq : (s.map List.tail).map (fun w => (pc,false)::w) = s := by
      rw [List.map_map]
      exact List.map_congr_left head |>.trans (List.map_id s)
    refine ⟨s.map List.tail,?_⟩
    have release := Step.release pc (s.map List.tail) (by simpa using empty)
    rwa [eq] at release

def Safe (s : Group) :=
  (∀ t, Reaches s t → Finished t ∨ Enabled t) ∧
  ¬ ∃ f : Nat → Group, f 0 = s ∧ ∀ i, Step (f i) (f (i+1))

theorem safe {s} (h : Aligned s) : Safe s := by
  refine ⟨fun t r => progress (invariant r h),?_⟩
  rintro ⟨f,_,steps⟩
  have bound (n : Nat) : cost (f n) + n ≤ cost (f 0) := by
    induction n with
    | zero => simp
    | succ n ih => have := decreases (steps n); omega
  have := bound (cost (f 0)+1)
  omega

end Hcu.Rendezvous
