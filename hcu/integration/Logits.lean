import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits

noncomputable section
namespace Hcu.Logits
open Spec
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits

variable {Q H D K S B R L P T M : ℕ}

-- Compare real query rows in a padded buffer. The interval may be empty.
set_option maxHeartbeats 1200000 in
theorem dense (split tile : ℕ) (x : Sm100MqaLogitsIn ℝ Q H D K S B)
    (old : Tensor ℝ [R,L]) (rows : Q ≤ R) (i : Fin Q) (c : Fin L) :
    let narrow := fun q : Fin Q => old (q.castLE rows)
    let y := (sm100_mqa_logits_spec Q H D K L S B R split tile).f_machine old x
    let z := (sm90_fp8_mqa_logits_spec Q H D K L).f_machine narrow x.toMqaLogitsIn
    y (i.castLE rows) c = z i c ∧
    (x.cu_seq_len_k_end i ≤ x.cu_seq_len_k_start i + c.val →
      y (i.castLE rows) c = narrow i c) := by
  intro narrow y z
  have eq : min i.val (Q-1) = i.val := by omega
  have qr : (fun (h : Fin H) (d : Fin D) =>
      Tensor.getAtOr x.q [i.val,h.val,d.val] (0 : ℝ)) = x.q i := by
    funext h d
    simp [Tensor.getAtOr,i.isLt,h.isLt,d.isLt]
  have wt : (fun h : Fin H => Tensor.getAtOr x.weights [i.val,h.val] (0 : ℝ)) = x.weights i := by
    funext h
    simp [Tensor.getAtOr,i.isLt,h.isLt]
  have agree : y (i.castLE rows) c = z i c := by
    simp only [y,z,sm100_mqa_logits_spec,sm90_fp8_mqa_logits_spec,mqaLogits,
      Fin.val_castLE,eq,Tensor.getOr,i.isLt,↓reduceDIte,↓reduceIte,qr,wt]
    rfl
  refine ⟨agree,?_⟩
  intro past
  rw [agree]
  simp [z,sm90_fp8_mqa_logits_spec,mqaLogits]
  intro inside
  exact False.elim (Nat.not_lt.mpr past inside)

-- The last physical page need not be full. SM90 can write a score beyond
-- the logical context. SM100 keeps the prior value at that same address.
set_option maxHeartbeats 1200000 in
theorem paged (split : ℕ)
    (x : sm100_paged_mqa_logits_In ℝ Q H D P T M S)
    (z : Sm90PagedMqaLogitsIn ℝ Q 1 H D P T M S)
    (same : z.toPagedMqaLogitsIn = x.toPagedMqaLogitsIn)
    (old : Tensor ℝ [Q,1,L]) (i : Fin Q) (c : Fin L) (pos : 0 < T) :
    let n : ℕ := x.context_lens i 0
    let a := (sm90_fp8_paged_mqa_logits_spec Q 1 H D P T M L S split).f_machine old z
    let b := (sm100_paged_mqa_logits_spec Q H D P T M L S split).f_machine old x
    let f := (pagedMqaLogits x.toPagedMqaLogitsIn : Tensor ℝ [Q,1,L])
    (c.val < n → a i 0 c = b i 0 c ∧ b i 0 c = f i 0 c) ∧
    (n ≤ c.val → c.val < ((n+T-1)/T)*T →
      (a i 0 c = b i 0 c ↔ f i 0 c = old i 0 c)) := by
  intro n a b f
  have read : c.val < ((n+T-1)/T)*T → a i 0 c = f i 0 c := by
    intro bound
    simp only [a,sm90_fp8_paged_mqa_logits_spec,same,Tensor.getOr]
    simp [f]
    intro tail
    exact False.elim (Nat.not_lt.mpr tail bound)
  have limit : n ≤ ((n+T-1)/T)*T := by
    by_contra bad
    have self : ((n+T-1)/T) < ((n+T-1)/T) := by
      rw [Nat.lt_div_iff_mul_lt pos]
      omega
    exact (Nat.lt_irrefl _) self
  constructor
  · intro active
    rw [read (lt_of_lt_of_le active limit)]
    have use : b i 0 c = f i 0 c := by
      simpa only [b,sm100_paged_mqa_logits_spec] using
        (ite_eq_left active : (if c.val < n then f i 0 c else old i 0 c) = f i 0 c)
    exact ⟨use.symm,use⟩
  intro past inside
  rw [read inside]
  have keep : b i 0 c = old i 0 c := by
    exact ite_eq_right (Nat.not_lt.mpr past)
  rw [keep]

end Hcu.Logits
#print axioms Hcu.Logits.dense
#print axioms Hcu.Logits.paged
