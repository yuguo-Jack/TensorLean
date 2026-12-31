noncomputable section
namespace Hcu.Masked.Packet
-- Decode a finite FP32 word. BF16 is embedded by concatenating 16
-- zero low bits. Signed zeros coincide in the real-valued error bound.
def exp32 (w : ℕ) := w / 8388608 % 256
def mant32 (w : ℕ) := w % 8388608 + if exp32 w = 0 then 0 else 8388608
def unit32 (e : ℕ) : ℝ := 2 ^ ((max 1 e : ℕ) - (150 : ℤ))
def word32 (w : ℕ) := (if w < 2147483648 then (1:ℝ) else -1) *
    (mant32 w : ℝ) * unit32 (exp32 w)

open Spec Spec.Numerics

-- Any natural less than 2^24 has a terminating FP32 representation.
theorem roundNat {d : ℕ} (hd : d < 2^24) : FloatFormat.fp32.round (d : ℝ) = (d : ℝ) := by
  by_cases h : d = 0
  · subst d
    rw [Nat.cast_zero,FloatFormat.round,ErrorBound.roundTo_zero]
  have pos : 0 < |(d:ℝ)| := abs_pos.mpr (by exact_mod_cast h)
  have upper : Int.log 2 |(d:ℝ)| < 24 := by
    by_contra! big
    have hlog := Int.zpow_log_le_self (b:=2) (by norm_num) pos
    have exp := (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ (2:ℕ)) big).trans hlog
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at exp
    norm_num at exp hd
    omega
  let e := max (Int.log 2 |(d:ℝ)|) FloatFormat.fp32.emin
  have le : e ≤ 23 := by
    unfold e
    rw [show FloatFormat.fp32.emin = -126 by decide]
    omega
  let k := (23-e).toNat
  have eq : (k : ℤ) = 23-e := by unfold k; omega
  have mul : ((↑((d:ℤ)*2^k)):ℝ) * 2^(e-23) = (d:ℝ) := by
    push_cast
    rw [mul_assoc,← zpow_natCast (2:ℝ) k,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),eq]
    simp
  have div : (d:ℝ) / 2^(e-23) = (↑((d:ℤ)*2^k):ℝ) := by
    rw [div_eq_iff (by positivity)]
    exact mul.symm
  have ul : ulp FloatFormat.fp32.p FloatFormat.fp32.emin (d:ℝ) = 2^(e-23) := by
    unfold ulp
    rw [show (FloatFormat.fp32.p : ℤ) - 1 = 23 by decide]
  have even (x : ℤ) : roundEven (x:ℝ) = x := by unfold roundEven; simp [Int.floor_intCast]
  rw [FloatFormat.round,roundTo,ul,div,even,mul_comm,mul]
end Hcu.Masked.Packet
end
