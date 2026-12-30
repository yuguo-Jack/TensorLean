import Hcu.Check.MaskedGrid

/-! The direct-launch inputs lie in [-3,3]. A hardware contract preserving
  integers up to 36864 is sufficient for all these products and all binary
  accumulator trees, including the 8+8 hypothesis. No claim for general BF16. -/
namespace Hcu.Masked.SmallDot
open Grid

inductive Tree where
  | zero
  | leaf (k : Nat)
  | add (left right : Tree)

def indices : Tree → List Nat
  | .zero => []
  | .leaf k => [k]
  | .add a b => indices a ++ indices b

def eval (term : Nat → Int) (round : Int → Int) : Tree → Int
  | .zero => 0
  | .leaf k => round (term k)
  | .add a b => round (eval term round a + eval term round b)

def Preserves (round : Int → Int) := ∀ a, a.natAbs ≤ 36864 → round a = a

theorem exactTree (term : Nat → Int) {round : Int → Int} (r : Preserves round)
    (tree : Tree) (small : (indices tree).length ≤ 4096)
    (bounded : ∀ k ∈ indices tree, (term k).natAbs ≤ 9) :
    eval term round tree = ((indices tree).map (fun i => term i)).sum ∧
    (eval term round tree).natAbs ≤ 9 * (indices tree).length := by
  induction tree with
  | zero => simp [eval,indices]
  | leaf k =>
    have h := bounded k (by simp [indices])
    simp [indices,eval,r (term k) (by omega),h]
  | add a b ia ib =>
    simp only [indices,List.length_append] at small
    obtain ⟨ea,ha⟩ := ia (by omega) (fun k hk => bounded k (List.mem_append_left _ hk))
    obtain ⟨eb,hb⟩ := ib (by omega) (fun k hk => bounded k (List.mem_append_right _ hk))
    have h := Int.natAbs_add_le (eval term round a) (eval term round b)
    simp only [eval,indices,List.map_append,List.sum_append,List.length_append,
      r (eval term round a + eval term round b) (by omega)]
    exact ⟨by rw [ea,eb],by omega⟩

private theorem permSum {xs ys : List Int} (total : xs.Perm ys) : xs.sum = ys.sum := by
    induction total with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp only [List.sum_cons]; omega
    | trans _ _ ih jh => exact ih.trans jh

def Exact (s : Shape) (ts : List Tile) : Prop :=
  ∀ (x : Inputs) (e i j : Nat), e < 2 → i < s.m → j < 256*s.panels → i < valid s e →
  (∀ k, k < 128*s.depth → (x.a e i k).natAbs ≤ 3 ∧ (x.b e j k).natAbs ≤ 3) →
  ∀ (round : Int → Int), Preserves round →
  ∀ (tree : Tree), (indices tree).Perm (List.range (128*s.depth)) →
    eval (term x e i j) round tree = run s ts x e i j ∧
    (run s ts x e i j).natAbs ≤ 36864

theorem exactDot {s : Shape} {ts : List Tile} (ok : gridOK s ts = true)
    (small : 128*s.depth ≤ 4096) : Exact s ts := by
  intro x e i j he hi hj validRow bounds round r tree order
  let f := term x e i j
  have len := order.length_eq
  rw [List.length_range] at len
  have b : ∀ k ∈ indices tree, (f k).natAbs ≤ 9 := by
    intro k hk
    obtain ⟨a,b⟩ := bounds k (List.mem_range.mp (order.mem_iff.mp hk))
    unfold f term
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul a b
  have ⟨exactEval,bound⟩ := exactTree f r tree (by omega) b
  have total := order.map f
  have eq : ((indices tree).map f).sum = ((List.range (128*s.depth)).map f).sum := by
    exact permSum total
  have target : run s ts x e i j = ((List.range (128*s.depth)).map f).sum := by
    rw [Grid.correct ok x e i j he hi hj]
    simp [reference, classify, show ¬(i ≥ s.m ∨ i/64 ≥ (valid s e+63)/64) by omega,validRow,f]
  rw [target, ← eq]
  exact ⟨exactEval,by rw [← exactEval]; omega⟩

end Hcu.Masked.SmallDot
