import Hcu.Check.Layout
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout

noncomputable section
namespace Hcu.Layout.NV
open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout

-- Byte codes exist from the upstream precondition alone. Outside the row
-- they must be zero, including the last partial word.
def Encodes (n : ℕ) (x : Fin n → ℝ) (f : ℕ → ℕ) : Prop :=
  (∀ i, f i < 256) ∧ (∀ i, n ≤ i → f i = 0) ∧
  ∀ i : Fin n, 1 ≤ f i ∧ f i ≤ 254 ∧
    (2 : ℝ) ^ ((unpack (pack4 f (i.val/4)) i.val : ℤ)-127) = x i

theorem codes {n : ℕ} (x : Fin n → ℝ) (h : ∀ i, IsUE8M0 (x i)) :
    ∃ f, Encodes n x f := by
  choose k lo hi eq using h
  let f := fun i : ℕ => if v : i < n then (k ⟨i,v⟩ + 127).toNat else 0
  have hf (i : Fin n) : f i = (k i + 127).toNat := by simp [f,i.isLt]
  have b : ∀ i, f i < 256 := by
    intro i
    by_cases v : i < n
    · have := hi ⟨i,v⟩
      rw [show f i = _ from hf ⟨i,v⟩]
      omega
    · simp [f,v]
  refine ⟨f,b,fun i v => by simp [f, Nat.not_lt.mpr v],?_⟩
  intro i
  have := lo i
  have := hi i
  rw [(recover f b i).2,hf,eq i,show ((k i + 127).toNat : ℤ)-127 = k i by omega]
  exact ⟨by omega,by omega,rfl⟩

variable {G M K : ℕ}

theorem packed (a : pack_fp32_into_ue8m0_In ℝ K M)
    (h : (pack_fp32_into_ue8m0_spec K M).Pre () a) (m : Fin M) :
    ∃ f, Encodes K (fun i => ((pack_fp32_into_ue8m0_spec K M).f_math () a).out i m) f :=
  codes _ (fun i => h.2.1 i m)

theorem both (a : transpose_and_pack_fp32_into_ue8m0_In ℝ G M K)
    (h : (transpose_and_pack_fp32_into_ue8m0_spec G M K).Pre () a) (g : Fin G) (m : Fin M) :
    ∃ f, Encodes K (fun i =>
      ((transpose_and_pack_fp32_into_ue8m0_spec G M K).f_math () a).out g m i) f :=
  codes _ (fun i => (h.1 g m i).1)

theorem transposed (a : transpose_fp32_In ℝ G M K) (g : Fin G) (m : Fin M) (k : Fin K) :
    let p := linear (stride M) (linear K g k) m
    p / stride M / K = g ∧ p / stride M % K = k ∧ p % stride M = m ∧
    p < (g.val+1)*K*stride M ∧
    ((transpose_fp32_spec G M K).f_math () a).out g m k = a.sf g m k := by
  have ⟨a,b,c,d⟩ := padded (g:=g.val) m.isLt k.isLt
  exact ⟨a,b,c,d,rfl⟩

#print axioms Hcu.Layout.NV.packed
#print axioms Hcu.Layout.NV.both
#print axioms Hcu.Layout.NV.transposed
end Hcu.Layout.NV
