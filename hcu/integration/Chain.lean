-- Loaded after the Dense and Dot adapters. The input does not have
-- fields for O, LSE, the intermediate probabilities or the row dot.
noncomputable section
namespace Hcu.Attention.Fold
open Output Finset Spec
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

abbrev Cotangent := (b : Fin 1) → Tensor ℝ [len b,2,64]
abbrev DotIn := flash_bwd_dot_do_o_kernel_In ℝ 1 2 64 len

def y (a : Fwd) := (flash_fwd_kernel_spec 1 2 1 64 len len).f_math () a

def dotInput (a : Fwd) (dy : Cotangent) : DotIn := ⟨(y a).o,dy,false⟩

def rowDot (a : Fwd) (dy : Cotangent) :=
  ((flash_bwd_dot_do_o_kernel_spec 1 2 64 len false).f_math 0 (dotInput a dy)).dsoftmax_sum

def live (a : Fwd) (r : Fin 128) (h : Fin 2) :=
  univ.filter fun j => visible (a.problem 0) h r j = true

def mass (a : Fwd) (r : Fin 128) (h : Fin 2) :=
  ∑ j ∈ live a r h, Real.exp (scores (a.problem 0) h r j)

def back (a : Fwd) (dy : Cotangent) : Bwd :=
  ⟨a,dy,(fun _ h r => Real.log (mass a r h)),rowDot a dy,fun _ => 0⟩

-- The denominator is accumulated in a shifted exponent frame. When a
-- nonzero value is raised before log, subtract the corresponding shift.
def logPath (m shift raise : ℝ) :=
  Real.log (m * Real.exp (-shift) * Real.exp raise) - raise + shift

theorem shiftLog {m : ℝ} (pos : 0 < m) (s u : ℝ) :
    logPath m s u = Real.log m := by
  unfold logPath
  rw [Real.log_mul (mul_pos pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  ring

set_option maxHeartbeats 1400000 in
theorem stats (a : Fwd) (dy : Cotangent) (r : Fin 128) (h : Fin 2)
    (nonempty : (live a r h).Nonempty) :
    (y a).softmax_lse 0 h r = ↑((back a dy).softmax_lse 0 h r) ∧
    (∀ s u, logPath (mass a r h) s u = (back a dy).softmax_lse 0 h r) ∧
    ∀ j, ((back a dy).PdS 0).2.1 h r j =
      (Tensor.softmax (z a r h) : Tensor ℝ [128]) j := by
  have pos : 0 < mass a r h := sum_pos (fun _ _ => Real.exp_pos _) nonempty
  have same : (univ.filter fun j => z a r h j ≠ ⊥) = live a r h := by
    ext j
    simp [z,live]
  have values : (∑ j ∈ live a r h, Real.exp (WithBot.unbotD 0 (z a r h j))) = mass a r h := by
    apply sum_congr rfl
    intro j hj
    simp [z,(mem_filter.mp hj).2]
  refine ⟨?_,shiftLog pos,?_⟩
  · change (if (live a r h).Nonempty then
        ↑(WithBot.unbotD 0 (if (univ.filter fun j => z a r h j ≠ ⊥).Nonempty then
          (↑(Real.log (∑ j ∈ univ.filter fun j => z a r h j ≠ ⊥,
            Real.exp (WithBot.unbotD 0 (z a r h j)))) : WithBot ℝ) else ⊥))
          else (⊤ : WithTop ℝ)) = ↑(Real.log (mass a r h))
    rw [same,values]
    simp [nonempty]
  intro j
  have denom : ∑ k, weight (z a r h k) = mass a r h := by
    rw [← values,← same,sum_filter]
    apply sum_congr rfl
    intro k _
    unfold weight
    split <;> simp_all
  change (if !(visible (a.problem 0) h r j) then (0 : ℝ)
    else Real.exp (scores (a.problem 0) h r j - Real.log (mass a r h))) =
      weight (z a r h j) / (∑ k, weight (z a r h k))
  rw [denom,Real.exp_sub,Real.exp_log pos]
  cases v : visible (a.problem 0) h r j <;> simp [weight,z,v]

-- Instantiate all four checked kernels with the SAME inputs and outputs.
-- The resulting error obligations still refer to the actual device steps.
def Chain (f : Raw.Code) (p : Dense.Program) (dot : Array Delta.Inst) (ps : Delta.Pairs)
    (v : Raw.Code) (u : Dense.Program) (q : Raw.Code) (w : Dense.Program) :=
  LSE.Linked f p v u q w ∧ Delta.Uses dot v u 1 ∧ Delta.Uses dot q w 2 ∧
  ∀ (a : Fwd) (dy : Cotangent), a.scale_softmax ≠ 0 → a.softcap = 0 →
    (∀ r h, (live a r h).Nonempty) →
    ∀ (r : Fin 128) (h : Fin 2) (d : Fin 64) (s t : ℝ),
    let b := back a dy
    let parts := fun l : Fin 8 => ((ps (r.val/32)).map fun ij =>
      dy 0 r h (Delta.column (l,⟨ij.1%8,by omega⟩)) *
      (y a).o 0 r h (Delta.column (l,⟨ij.2%8,by omega⟩))).sum
    Bound f p .out r h d (fw a r h d s t) ((y a).o 0 r h d) ∧
    (y a).softmax_lse 0 h r = ↑(b.softmax_lse 0 h r) ∧
    (∀ raise, logPath (mass a r h) t raise = b.softmax_lse 0 h r) ∧
    Delta.Written dot h r ∧
    Butterfly.exchange 1 (Butterfly.exchange 2 (Butterfly.exchange 4 parts)) 0 =
      b.dsoftmax_sum 0 h r ∧
    (∀ j, (b.PdS 0).2.1 h r j = (Tensor.softmax (z a r h) : Tensor ℝ [128]) j) ∧
    Bound v u .dk r h d (dk b r h d) ((main.f_math 0 b).dk 0 r h d) ∧
    Bound v u .dv r h d (dv b r h d) ((main.f_math 0 b).dv 0 r h d) ∧
    Bound q w .dq r h d (dq b r h d) (queryResult b r h d)

set_option maxHeartbeats 1800000 in
theorem chain {f p dot ps v u q w rf ef rv ev rq eqn}
    (fw0 : StoreJoin.Checked f p 0 rf ef) (dc : Delta.Checked dot ps)
    (kv : StoreJoin.Checked v u 1 rv ev) (dq0 : StoreJoin.Checked q w 2 rq eqn) :
    Chain f p dot ps v u q w := by
  refine ⟨LSE.link fw0 kv dq0,Delta.uses dc.1 kv,Delta.uses dc.1 dq0,?_⟩
  intro a dy nz cap rows r h d s t b parts
  obtain ⟨ls,lp,prob⟩ := stats a dy r h (rows r h)
  obtain ⟨write,_,exchange⟩ := Delta.value dc (dotInput a dy) 0 r h false
  obtain ⟨k,v⟩ := keyValue kv b r h d nz
  exact ⟨forward fw0 a r h d s t,ls,lp t,write,exchange,prob,k,v,query dq0 b r h d nz cap⟩

#print axioms Hcu.Attention.Fold.chain
end Hcu.Attention.Fold
end
