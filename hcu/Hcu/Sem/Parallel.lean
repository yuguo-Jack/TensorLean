import Std

/-! One scheduler step executes exactly one local step of one unfinished
task, without changing the position of any task. Cores can be selected
arbitrarily. A task cannot observe a sibling before the next join. -/
namespace Hcu.Parallel

variable {α β : Type}
abbrev Op (α β : Type) := α → Except String (α ⊕ β)
inductive Task (α β : Type) where
  | live (fuel : Nat) (s : α)
  | done (value : Except String β)

variable (op : Op α β)

def next (n : Nat) (s : α) : Task α β :=
  match n with
  | 0 => .done (.error "parallel task fuel exhausted")
  | k+1 =>
    match op s with
    | .error e => .done (.error e)
    | .ok (.inl t) => .live k t
    | .ok (.inr v) => .done (.ok v)

-- Tail recursion matters for the 8192-instruction wave budget.
def run : Nat → α → Except String β
  | 0, _ => .error "parallel task fuel exhausted"
  | k+1, s =>
    match op s with
    | .error e => .error e
    | .ok (.inl t) => run k t
    | .ok (.inr v) => .ok v

def value : Task α β → Except String β
  | .live k s => run op k s
  | .done v => v

def rank : Task α β → Nat
  | .live n _ => n+1
  | .done _ => 0

theorem invariant (k : Nat) (s : α) :
    value op (next op k s) = value op (.live k s) ∧
    rank (next op k s) < rank (β := β) (.live k s) := by
  cases k with
  | zero => exact ⟨rfl,by simp [rank,next]⟩
  | succ n =>
    simp only [value,run,next]
    cases e : op s with
    | error => exact ⟨rfl,by simp [rank]⟩
    | ok t =>
      cases t
      · exact ⟨rfl,by simp [rank]⟩
      · exact ⟨rfl,by simp [rank]⟩

abbrev Pool (α β : Type) := List (Task α β)
def weight (xs : Pool α β) := (xs.map rank).sum

inductive Step : Pool α β → Pool α β → Prop where
  | pick (l r : Pool α β) (k : Nat) (s : α) :
    Step (l ++ .live k s :: r) (l ++ next op k s :: r)

inductive Reaches : Pool α β → Pool α β → Prop where
  | refl (xs) : Reaches xs xs
  | more {xs ys zs} : Step op xs ys → Reaches ys zs → Reaches xs zs

theorem step {xs ys} (h : Step op xs ys) :
    xs.map (value op) = ys.map (value op) ∧ weight ys < weight xs := by
  cases h with
  | pick l r k s =>
    obtain ⟨same,less⟩ := invariant op k s
    simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons,same]
    exact ⟨trivial,by omega⟩

theorem finite (path : Nat → Pool α β) (h : ∀ n, Step op (path n) (path (n+1))) : False := by
  have bound (i : Nat) : weight (path i) + i ≤ weight (path 0) := by
    induction i with
    | zero => simp
    | succ i ih => have := (step op (h i)).2; omega
  have := bound (weight (path 0) + 1)
  omega

def terminal (vs : List (Except String β)) : Pool α β := vs.map Task.done

theorem progress (xs : Pool α β) :
    xs = terminal (xs.map (value op)) ∨ ∃ ys, Step op xs ys := by
  induction xs with
  | nil => exact .inl rfl
  | cons t ts ih =>
    cases t with
    | live k s => exact .inr ⟨_,Step.pick [] ts k s⟩
    | done v =>
      rcases ih with h|⟨ys,h⟩
      · exact .inl (congrArg (Task.done v :: ·) h)
      · right
        cases h with
        | pick l r k s => exact ⟨_,Step.pick (.done v :: l) r k s⟩

theorem completes (xs : Pool α β) : Reaches op xs (terminal (xs.map (value op))) := by
  rcases progress op xs with h|⟨ys,h⟩
  · rw [← h]; exact .refl _
  · rw [(step op h).1]
    exact .more h (completes ys)
termination_by weight xs
decreasing_by exact (step op h).2

theorem unique {xs ys} (h : Reaches op xs ys) :
    xs.map (value op) = ys.map (value op) := by
  induction h with
  | refl => rfl
  | more t _ ih => exact (step op t).1.trans ih

abbrev Scheduler (α β : Type) := Pool α β → List (Except String β)
def Legal (schedule : Scheduler α β) :=
  ∀ xs, Reaches op xs (terminal (schedule xs))

theorem serial : Legal op (List.map (value op)) := completes op

theorem deterministic {schedule : Scheduler α β} (h : Legal op schedule) :
    schedule = List.map (value op) := by
  funext xs
  have a := unique op (h xs)
  simpa [terminal,Function.comp_def,value] using a.symm

end Hcu.Parallel
