noncomputable section
namespace Hcu.Attention.GainScore
open Hcu.Masked.Packet (word32)
open CausalFlow QueryProbability
open LogStatistic (Input z)
open ScheduledDot (rn)
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

def gain := word32 0x3e0293ee
def scale := word32 0x3db504f3
def inner (x : Input) (i j : Fin 129) (h : Fin 2) : ℝ :=
  ∑ k : Fin 128, x.q 0 i h k * x.k 0 j h k

theorem plain {x : Input} (i j : Fin 129) (h : Fin 2)
    (cap : x.softcap = 0) (slopes : x.alibi_slopes = none)
    (vis : visible (x.problem 0) h i j = true) :
    z x i h j = ↑(x.scale_softmax * inner x i j h) := by
  simp only [z,vis,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  simp only [scores,BatchAttn.problem,cap,slopes,Option.map_none,↓reduceIte]
  change (↑(x.scale_softmax * (∑ k : Fin 128, x.q 0 i h k * x.k 0 j (Spec.Tensor.divIdx (a:=2) (b:=1) h) k) - (0:ℝ)) : WithBot ℝ) = _
  have heads : Spec.Tensor.divIdx (a:=2) (b:=1) h = h := by
    ext; simp [Spec.Tensor.divIdx]
  rw [heads,sub_zero]
  rfl

theorem calibrated : |ln2*gain - scale| ≤ 0.0000000024 ∧ |ln2*gain| ≤ 0.089 := by
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  simp only [abs_le,ln2]
  norm_num [gain,scale,word32,Hcu.Masked.Packet.mant32,
    Hcu.Masked.Packet.unit32,Hcu.Masked.Packet.exp32]
  constructor <;> constructor <;> linarith

theorem changed : rn (1*scale+0) + 1/64 < rn (1*gain+0) := by
  have a : 0.088 < scale ∧ scale < 0.089 ∧ 0.127 < gain ∧ gain < 0.128 := by
    norm_num [gain,scale,word32,Hcu.Masked.Packet.mant32,
      Hcu.Masked.Packet.unit32,Hcu.Masked.Packet.exp32]
  have s := abs_le.mp (small (x:=scale) (by rw [abs_le]; constructor <;> linarith))
  have g := abs_le.mp (small (x:=gain) (by rw [abs_le]; constructor <;> linarith))
  rw [one_mul,one_mul,add_zero,add_zero]
  linarith

open Raw WidePack
open ScheduledGradient (ops)
open ScheduledDot (ulpBudget)

def discrepancy (s d : ℝ) := 0.089*|s-d| + 0.0000000024*|d|

theorem splitError (s d : ℝ) :
    |ln2*(s*gain)-scale*d| ≤ discrepancy s d := by
  rw [show ln2*(s*gain)-scale*d = ln2*gain*(s-d)+(ln2*gain-scale)*d by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul (ln2*gain) _,abs_mul (ln2*gain-scale) _]
  exact add_le_add (mul_le_mul_of_nonneg_right calibrated.2 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right calibrated.1 (abs_nonneg _))

-- The unresolved QK term is the error of the actual score operand
-- against the independent 128-term NV product, before scaling.
def upper (s d a l err ε : ℝ) :=
  let u := s*gain
  ε + max (Real.exp (ln2*argument coef u a)) (Real.exp (scale*d-l)) *
    (|ln2| * (ulpBudget (stage coef u a) + ulpBudget (coef*a)) +
      discrepancy s d + |ln2*coef+1| * |a| + err)

theorem propagate (s d a l err ε : ℝ) :
    probBudget (s*gain) a (scale*d) l err ε ≤ upper s d a l err ε := by
  unfold probBudget upper budget
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    ((Real.exp_pos _).le.trans (le_max_left _ _)))
  exact add_le_add (add_le_add (add_le_add le_rfl (splitError s d)) le_rfl) le_rfl

def Field (arg : ℕ → ℕ) := arg 0xdc = 0x3e0293ee ∧ arg 0xd8 = 0x3db504f3

def Checked (c : Code) (fs : List Flow) (q : Bool) :=
  Sync.graph (Gain.redirect c q) = Sync.graph c ∧
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, ∀ y, Arrive g f.affine y →
  ∀ exp2 v sg arg, Field arg →
    Gain.Machine c g v sg word32 arg → Sem c g (ops exp2) v →
    operand v f y = v y f.score 2 * gain ∧
    (∀ (x : Input) (i j : Fin 129) (h : Fin 2), x.softcap = 0 → x.alibi_slopes = none →
      x.scale_softmax = scale → visible (x.problem 0) h i j = true →
      let d := inner x i j h
      z x i h j = ↑(scale*d) ∧
      |ln2*operand v f y-scale*d| ≤ discrepancy (v y f.score 2) d ∧
      ∀ a l err ε : ℝ, probBudget (operand v f y) a (scale*d) l err ε ≤
        upper (v y f.score 2) d a l err ε) ∧
    (∀ v' sg', Gain.Machine (Gain.redirect c q) g v' sg' word32 arg →
      Sem (Gain.redirect c q) g (ops exp2) v' →
      v y f.score 2 = 1 → v' y f.score 2 = 1 → v y f.bias 2 = 0 → v' y f.bias 2 = 0 →
      v' (f.affine::y) f.z 2 + 1/64 < v (f.affine::y) f.z 2)

theorem certify {c fs q} (ok : Gain.Fault c fs q) : Checked c fs q := by
  refine ⟨ok.1,?_⟩
  intro g graph f hf y path exp2 v sg arg cfg mach sem
  obtain ⟨use,fma⟩ := ok.2.1 g graph f hf y path mach sem
  rw [cfg.1] at use fma
  have u : operand v f y = v y f.score 2 * gain := by rw [operand,use]; rfl
  refine ⟨u,?_,?_⟩
  · intro x i j h cap slopes value vis d
    rw [plain i j h cap slopes vis,value,u]
    exact ⟨rfl,splitError _ _,propagate _ _⟩
  · intro v' sg' mach' sem' s s' b b'
    have alt := (ok.2.2 g (ok.1.trans graph) f hf y path mach' sem').2
    rw [fma,alt,cfg.2,s,s',b,b']
    exact changed

#print axioms certify
end Hcu.Attention.GainScore
end
