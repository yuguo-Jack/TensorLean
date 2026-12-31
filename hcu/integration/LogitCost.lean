noncomputable section
namespace Hcu.Attention.LogitCost
open Raw WidePack CausalFlow DynamicChain
open LogStatistic (Input z)
open LogitPath (anchor port file Follows Outcome)
open Hcu.Masked.Packet (word32)
open DirectCost (Pair exactSum mismatch price)
open GainScore (scale gain inner)
open ScheduledGradient (ops)
open QueryProbability (operand ln2 stage argument coef probBudget)
open ScheduledDot (ulpBudget)
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

def refPairs (x : Input) (i j : Fin 129) (h : Fin 2) :=
  List.ofFn fun k : Fin 128 => (x.q 0 i h k,x.k 0 j h k)

theorem canonical {x i j h ps} (order : List.Perm ps (refPairs x i j h)) :
    ps.length = 128 ∧ exactSum ps = inner x i j h := by
  refine ⟨by rw [order.length_eq]; simp only [refPairs,List.length_ofFn],?_⟩
  unfold exactSum
  rw [(order.map _).sum_eq,refPairs,List.map_ofFn,Fin.sum_ofFn]
  rfl

def cost (d amount : ℝ) := 0.089*amount+0.0000000024*|d|

def upper (s d amount a l err ε : ℝ) :=
  let u := s*gain
  ε + max (Real.exp (ln2*argument coef u a)) (Real.exp (scale*d-l)) *
    (|ln2| * (ulpBudget (stage coef u a) + ulpBudget (coef*a)) +
      cost d amount + |ln2*coef+1| * |a| + err)

theorem propagate {s d amount : ℝ} (small : |s-d| ≤ amount) (a l err ε : ℝ) :
    GainScore.upper s d a l err ε ≤ upper s d amount a l err ε := by
  unfold GainScore.upper upper
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    ((Real.exp_pos _).le.trans (le_max_left _ _)))
  have step : GainScore.discrepancy s d ≤ cost d amount :=
    add_le_add (mul_le_mul_of_nonneg_left small (by norm_num)) le_rfl
  exact add_le_add (add_le_add (add_le_add le_rfl step) le_rfl) le_rfl

-- The same register file is used at the score, the MMACs, the
-- selected conditional path and the scale broadcast. Scalar copies
-- observe bit patterns from the same SGPR history.
def arithmetic (c : Code) (l : Reconverge.Labels) (g : Sync.Graph) (f : Flow)
    (ys : Hist) (flag : LogitPath.Flags) (es : List Visit) (d : ℕ) :=
  ∀ (v : Wave ℝ) lane, lane < 64 →
  ∀ (sg : Hist → ℕ → ℕ) arg exp2 mac neg,
    let scalar := fun y r => word32 (sg y r)
    GainScore.Field arg →
    Gain.Machine c g (v lane) sg word32 arg →
    LogitPath.Machine c g l flag (file v scalar lane) neg →
    Accumulator.Local c true g l v scalar (ops exp2) mac 0 →
    let s := v lane ys f.score 2
    let u := operand (v lane) f ys
    u = s*gain ∧ (stream v lane d es).length = 128 ∧
    ∀ (x : Input) i j h ps, List.Perm ps (refPairs x i j h) →
      let D := inner x i j h
      let E := price v mac lane d es ps
      |s-D| ≤ E ∧
      (x.softcap = 0 → x.alibi_slopes = none → x.scale_softmax = scale →
        visible (x.problem 0) h i j = true →
        z x i h j = ↑(scale*D) ∧ |ln2*u-scale*D| ≤ cost D E ∧
        ∀ a l err ε : ℝ, probBudget u a (scale*D) l err ε ≤ upper s D E a l err ε)

-- Keep the mask outcome in an extended codomain. A finite value
-- cannot represent a hidden NV coordinate and vice versa, regardless
-- of any approximation to the finite score.
def model (s : ℝ) : LogitPath.Result → WithBot ℝ
  | .masked .. => ⊥
  | .matrix .. => ↑s

def finite : LogitPath.Result → Bool
  | .masked .. => false
  | .matrix .. => true

def AgainstMask (out : LogitPath.Result) :=
  ∀ (x : Input) (i j : Fin 129) (h : Fin 2),
    x.window_size_left < 0 → x.window_size_right = 0 →
    finite out ≠ decide (j ≤ i) → ∀ s, model s out ≠ z x i h j

theorem mismatchMask (out : LogitPath.Result) : AgainstMask out := by
  intro x i j h left right bad s
  have vis : visible (x.problem 0) h i j = decide (j ≤ i) := by
    simp [visible,BatchAttn.problem,left,right,LogStatistic.len]
  cases out <;> cases d : decide (j ≤ i) <;> simp [model,finite,z,vis,d] at bad ⊢

def Checked (c : Code) (l : Reconverge.Labels) (q : Bool) (view : Accumulator.View)
    (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, ∃ s ∈ DeltaUse.slots q,
    LogitPath.same c q fs f s = true ∧
    let a := anchor q s
    let r := port c q s
    ∀ ys, Accumulator.Path g view false f.affine ys →
    ∀ flag, ∃ out, Follows c l flag a r ys (256+f.score) out ∧
      LogitPath.replay c l flag a r ys (256+f.score) = some out ∧ AgainstMask out ∧
      match out with
      | .masked .. => Outcome c l g f ys flag a r out
      | .matrix _ => ∃ es d, es.length = 8 ∧ d < 4 ∧
        (∀ e ∈ es, Arrive g e.1.pc e.2) ∧ arithmetic c l g f ys flag es d

theorem certify {c l q view qs fs}
    (flow : LogitPath.Checked c l q view qs fs) (cfg : GainScore.Checked c fs q) :
    Checked c l q view fs := by
  intro g graph f hf
  obtain ⟨slot,hs,same,_,choose⟩ := flow g graph f hf
  refine ⟨slot,hs,same,?_⟩
  intro anchorPC reg ys path flag
  obtain ⟨out,link,replay,_,outcome⟩ := choose ys path flag
  refine ⟨out,link,replay,mismatchMask out,?_⟩
  cases out with
  | masked => exact outcome
  | matrix y =>
    obtain ⟨es,d,len,hd,reach,run⟩ := outcome
    refine ⟨es,d,len,hd,reach,?_⟩
    intro v lane hl sg arg exp2 mac neg scalar field karg pick localOps
    obtain ⟨size,_,eq⟩ := run localOps pick hl
    have verified := cfg.2 g graph f hf ys path.1 exp2 (v lane) sg arg field karg (localOps.machine.alu lane hl)
    refine ⟨verified.1,size,?_⟩
    intro x i j h ps perm D E
    obtain ⟨sz,ref⟩ := canonical perm
    have close : |v lane ys f.score 2-D| ≤ E := by
      unfold D
      rw [eq,← ref]
      have localError := DirectCost.error v mac lane d 0 es
      rw [zero_add] at localError
      exact (abs_sub_le _ _ _).trans (add_le_add localError (DirectCost.compare (size.trans sz.symm)))
    refine ⟨close,?_⟩
    intro cap slopes value vis
    obtain ⟨target,part,next⟩ := verified.2.1 x i j h cap slopes value vis
    refine ⟨target,part.trans ?_,fun a l err ε => (next a l err ε).trans (propagate close ..)⟩
    exact add_le_add (mul_le_mul_of_nonneg_left close (by norm_num)) le_rfl

#print axioms certify
end Hcu.Attention.LogitCost
end

namespace Hcu.Attention.KVVisibility
noncomputable section
open LogStatistic (Input z)
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open KVMask

def expected (x : Input) (i j : Fin 129) (h : Fin 2) (r : ℕ) :=
  if visible (x.problem 0) h i j then Atom.score r else Atom.neg

theorem spec (x : Input) (i j : Fin 129) (h : Fin 2) (r : ℕ)
    (left : x.window_size_left < 0) (right : x.window_size_right = 0) :
    expected x i j h r = if j.val ≤ i.val then .score r else .neg := by
  simp [expected,visible,BatchAttn.problem,left,right,LogStatistic.len]

def Checked (c : Raw.Code) :=
  ∀ (x : Input) (h : Fin 2), x.window_size_left < 0 → x.window_size_right = 0 →
    (∀ s ∈ DeltaUse.slots false, ∀ b t n, b < 2 → t < 256 → n < KVStats.steps b s.alt →
      ∀ hi : query s n t < 129, ∀ hj : key s b t < 129,
        project c s b n t = some (expected x ⟨_,hi⟩ ⟨_,hj⟩ h (LogitPath.port c false s))) ∧
    (project (editLane c) first 0 2 17 ≠ some (expected x 4 1 h (LogitPath.port c false first))) ∧
    (cell (edit c) first 0 2 0 ≠ some (expected x 0 0 h (LogitPath.port c false first)))

theorem certify {c} (ok : Certificate c) (bad : Fault c) : Checked c := by
  intro x h left right
  refine ⟨?_,?_,?_⟩
  · intro s hs b t n hb ht hn hi hj
    rw [spec _ _ _ _ _ left right]
    exact ok.1 s hs b t n hb ht hn
  · rw [ok.2.2.2.2.2,spec _ _ _ _ _ left right]
    simp
  · rw [bad.2.2.2,spec _ _ _ _ _ left right]
    simp

#print axioms certify
end
end Hcu.Attention.KVVisibility

namespace Hcu.Attention.QueryVisibility
noncomputable section
open LogStatistic (Input)
open QueryMask

def Checked (c : Raw.Code) :=
  ∀ (x : Input) (h : Fin 2), x.window_size_left < 0 → x.window_size_right = 0 →
    (∀ s ∈ DeltaUse.slots true, ∀ n t, n < trips s.alt → t < 256 →
      ∀ hi : query s t < 129, ∀ hj : key s n t < 129,
        project c s n t = some (KVVisibility.expected x ⟨_,hi⟩ ⟨_,hj⟩ h (LogitPath.port c true s))) ∧
    (∀ s ∈ DeltaUse.slots true, ∀ n t, n < trips s.alt → t < 256 →
      129 ≤ key s n t → project c s n t = some .neg) ∧
    project (edit c) first 1 0 ≠ some (KVVisibility.expected x 0 0 h (LogitPath.port c true first))

theorem certify {c} (ok : QueryMask.Checked c) : Checked c := by
  intro x h left right
  refine ⟨?_,?_,?_⟩
  · intro s hs n t hn ht hi hj
    rw [ok.1 s hs n t hn ht,KVVisibility.spec _ _ _ _ _ left right]
    simp only [hj,true_and]
  · intro s hs n t hn ht outside
    rw [ok.1 s hs n t hn ht,ite_eq_right (fun z => Nat.not_lt.mpr outside z.1)]
  · rw [ok.2.2.2.2,KVVisibility.spec _ _ _ _ _ left right]
    simp

#print axioms certify
end
end Hcu.Attention.QueryVisibility
