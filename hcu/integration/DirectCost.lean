noncomputable section
namespace Hcu.Attention.DirectCost
open DynamicChain Raw
open CausalFlow

abbrev Pair := ℝ × ℝ
def exactSum (ps : List Pair) := (ps.map fun p => p.1*p.2).sum
def operands (v : Wave ℝ) (lane d : ℕ) (e : Visit) := pairs v e.2 e.1.a e.1.b lane d

-- Charge only the local residual of the instruction at its actual
-- running accumulator and with its actual sixteen operand pairs.
def charges (v : Wave ℝ) (mac : Mac ℝ) (lane d : ℕ) : ℝ → List Visit → ℝ
  | _, [] => 0
  | c, e::es =>
    let next := issueAt v mac lane d c e
    |next - (c + exactSum (operands v lane d e))| + charges v mac lane d next es

theorem error (v : Wave ℝ) (mac : Mac ℝ) (lane d : ℕ) (c : ℝ) (es : List Visit) :
    |es.foldl (issueAt v mac lane d) c - (c + exactSum (stream v lane d es))| ≤
      charges v mac lane d c es := by
  induction es generalizing c with
  | nil => simp [stream,exactSum,charges]
  | cons e es ih =>
    let next := issueAt v mac lane d c e
    let add := exactSum (operands v lane d e)
    let rest := exactSum (stream v lane d es)
    have eq : exactSum (stream v lane d (e::es)) = add + rest := by
      simp [stream,exactSum,add,rest,operands,List.sum_append]
    rw [eq,← add_assoc,charges,List.foldl_cons,add_comm |next - (c + add)|]
    refine (abs_sub_le _ (next + rest) _).trans (add_le_add (ih next) ?_)
    rw [add_sub_add_right_eq_sub]

-- Pair-level discrepancy against a supplied order of the independent
-- matrix operands. A permutation lets the argument follow K reordering.
def mismatch (actual expected : List Pair) :=
  ((actual.zip expected).map fun t => |t.1.1*t.1.2 - t.2.1*t.2.2|).sum

theorem compare {a b : List Pair} (len : a.length = b.length) :
    |exactSum a - exactSum b| ≤ mismatch a b := by
  induction a generalizing b with
  | nil =>
    have empty : b = [] := List.length_eq_zero_iff.mp len.symm
    simp [empty,mismatch]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      specialize ih (b:=ys) (by simpa using len)
      change |(x.1*x.2 + exactSum xs) - (y.1*y.2 + exactSum ys)| ≤ _
      rw [add_sub_add_comm]
      simpa [mismatch] using (abs_add_le (x.1*x.2-y.1*y.2) (exactSum xs-exactSum ys)).trans (add_le_add le_rfl ih)

def refPairs (x : LogStatistic.Input) (a : Wide.RowInput) (i j : Fin 129) (h : Fin 2) :=
  List.ofFn fun k : Fin 128 => (a.dout 0 i h k,x.v 0 j h k)
def reference (x : LogStatistic.Input) (a : Wide.RowInput) (i j : Fin 129) (h : Fin 2) :=
  ∑ k : Fin 128, a.dout 0 i h k * x.v 0 j h k

theorem canonical {x a i j h ps} (order : List.Perm ps (refPairs x a i j h)) :
    ps.length = 128 ∧ exactSum ps = reference x a i j h := by
  refine ⟨by rw [order.length_eq]; simp only [refPairs,List.length_ofFn],?_⟩
  unfold exactSum
  rw [(order.map _).sum_eq]
  rw [refPairs,List.map_ofFn,Fin.sum_ofFn]
  rfl

def price (v : Wave ℝ) (mac : Mac ℝ) (lane d : ℕ) (es : List Visit) (ps : List Pair) :=
  charges v mac lane d 0 es + mismatch (stream v lane d es) ps

open ScheduledGradient (Source dot cost)
open ScheduledDot (BadRow values costs shift)
open QueryProbability (probBudget)

def Bound (s : Source) (i j : Fin 129) (h : Fin 2) (x : LogStatistic.Input)
    (y p dp u a score l err ε budget : ℝ) :=
  let out := values s.oBase s.output i h
  let rad := Fold.roundCost (costs (s.trees (Wide.stripe i)) (ScheduledDot.products s.input i h out))
  let ref := Real.exp (score-l)
  let e := probBudget u a score l err ε
  |p-ref| ≤ e ∧ (BadRow s.oBase s.output i h ∨
    |y - ref*(reference x s.input i j h-Wide.reference s.input i h)| ≤
      Fold.jacCost ref (dp-dot s i h) e budget (|shift s.input i h out|+rad) (cost (dot s i h) p dp))

theorem applyGradient {x s i j h y p dp u a score l err ε budget}
    (out : QueryProbability.Bound s i h y p dp u a score l err ε)
    (prod : |dp - reference x s.input i j h| ≤ budget) :
    Bound s i j h x y p dp u a score l err ε budget := by
  refine ⟨out.1,?_⟩
  rcases out.2 with bad | ok
  · exact .inl bad
  exact .inr (ok _ _ prod)

def Checked (c : Code) (l : Reconverge.Labels) (view : Accumulator.View)
    (qs : List Chain) (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, f.mul ≠ 0 →
    ∀ p, Accumulator.Path g view false f.dpPC p →
    ∃ es : List Visit, ∃ d, d < 4 ∧ es.length = 8 ∧
    (∃ q ∈ qs, q.transposed = false ∧ es.map Prod.fst = q.steps) ∧
    (∀ e ∈ es, WidePack.Arrive g e.1.pc e.2) ∧
    ∀ {v : Wave ℝ} {sg o mac}, Accumulator.Local c true g l v sg o mac 0 →
    ∀ lane, lane < 64 → (stream v lane d es).length = 128 ∧
    ∀ x a i j h ps, List.Perm ps (refPairs x a i j h) →
      let dp := v lane (f.dpPC::p) f.dp 2
      let budget := price v mac lane d es ps
      |dp - reference x a i j h| ≤ budget ∧
      ∀ s : Source, s.input = a → ∀ y pr u lse score l err ε,
        QueryProbability.Bound s i h y pr dp u lse score l err ε →
        Bound s i j h x y pr dp u lse score l err ε budget

theorem certify {c l view qs fs} (ok : Direct.Checked c l view qs fs) :
    Checked c l view qs fs := by
  intro g graph f hf sub p path
  obtain ⟨q,hq,s,ss,d,head,dir,len,hd,_,_,run⟩ := ok g graph f hf sub
  obtain ⟨y,tail,tr,_,eval⟩ := run p path
  have sz : tail.length = 7 := by simpa [← tr.1] using len
  refine ⟨(s,y)::tail,d,hd,by rw [List.length_cons,sz],⟨q,hq,dir,by rw [List.map_cons,tr.1,head]⟩,tr.2.2.1,?_⟩
  intro v sg o mac localOps lane hl
  obtain ⟨count,eq⟩ := eval localOps lane hl
  refine ⟨count,?_⟩
  intro x a i j h ps perm
  obtain ⟨size,ref⟩ := canonical perm
  dsimp only
  suffices close : |v lane (f.dpPC::p) f.dp 2 - reference x a i j h| ≤ price v mac lane d ((s,y)::tail) ps by
    refine ⟨close,?_⟩
    intro src input out pr u lse score l err ε ready
    apply applyGradient ready
    rw [input]
    exact close
  rw [eq,← ref]
  have partialError := error v mac lane d 0 ((s,y)::tail)
  rw [zero_add] at partialError
  exact (abs_sub_le _ _ _).trans (add_le_add partialError (compare (count.trans size.symm)))

#print axioms certify
end Hcu.Attention.DirectCost
end
