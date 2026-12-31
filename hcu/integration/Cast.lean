noncomputable section
namespace Hcu.Masked.Packet
open Spec Spec.Numerics Hcu.Masked.Grid Hcu.Accumulation
-- Decode a finite FP32 word. BF16 is embedded by concatenating 16
-- zero low bits. Signed zeros coincide in the real-valued error bound.
def exp32 (w : ℕ) := w / 8388608 % 256
def mant32 (w : ℕ) := w % 8388608 + if exp32 w = 0 then 0 else 8388608
def unit32 (e : ℕ) : ℝ := 2 ^ ((max 1 e : ℕ) - (150 : ℤ))
def word32 (w : ℕ) := (if w < 2147483648 then (1:ℝ) else -1) *
    (mant32 w : ℝ) * unit32 (exp32 w)
def stored (w : ℕ) := epilogue w * 65536

-- Reject nonfinite inputs and values that round to a BF16 infinity,
-- including the midpoint that rounds up from the largest finite BF16.
def SafeCast (w : ℕ) := w < 4294967296 ∧ w%2147483648 < 0x7f7f8000

def aligned (w : ℕ) := mant32 (stored w) *
    (if max 1 (exp32 (stored w)) = max 1 (exp32 w) then 1 else 2)

theorem alignedBound {w} (ok : SafeCast w) :
    stored w < 4294967296 ∧ exp32 (stored w) < 255 ∧
    (stored w < 2147483648 ↔ w < 2147483648) ∧
    (max 1 (exp32 (stored w)) = max 1 (exp32 w) ∨
      max 1 (exp32 (stored w)) = max 1 (exp32 w) + 1) ∧
    aligned w ≤ mant32 w + 32768 ∧ mant32 w ≤ aligned w + 32768 := by
  unfold SafeCast at ok
  have close : stored w ≤ w + 32768 ∧ w ≤ stored w + 32768 := by
    unfold stored epilogue
    rw [Nat.mod_eq_of_lt (by omega : w + w/65536%2 + 32767 < 2^32)]
    omega
  have sign : (stored w < 2147483648 ↔ w < 2147483648) ∧
      (stored w)%2147483648 ≤ w%2147483648 + 32768 ∧
      w%2147483648 ≤ (stored w)%2147483648 + 32768 := by
    have top : stored w / 2147483648 = w / 2147483648 := by
      unfold stored epilogue
      rw [Nat.mod_eq_of_lt (by omega : w + w/65536%2 + 32767 < 2^32)]
      rcases (show w / 2147483648 = 0 ∨ w / 2147483648 = 1 by omega) with h|h <;> omega
    omega
  have splitWord (z : ℕ) : z%2147483648 = z%8388608 + 8388608 * exp32 z := by
    exact @Nat.mod_mul 8388608 256 z
  have b := splitWord w
  have a := splitWord (stored w)
  have lo : exp32 w ≤ exp32 (stored w) := by
    have m : w/8388608 ≤ stored w/8388608 := by
      unfold stored epilogue
      rw [Nat.mod_eq_of_lt (by omega : w + w/65536%2 + 32767 < 2^32)]
      have : w / 8388608 * 128 ≤ (w + w / 65536 % 2 + 32767) / 65536 := by omega
      omega
    have d (z : ℕ) : z/8388608 = exp32 z + 256*(z/2147483648) := by
      unfold exp32
      rw [show z/2147483648 = z/8388608/256 by rw [Nat.div_div_eq_div_mul]]
      exact (Nat.mod_add_div _ _).symm
    rw [d w,d (stored w)] at m
    omega
  have hi : exp32 (stored w) ≤ exp32 w + 1 := by omega
  have carry : exp32 w < exp32 (stored w) → stored w%8388608 = 0 := by
    intro bigger
    have multiple : stored w % 65536 = 0 := by simp [stored]
    have : stored w % 8388608 < 65536 := by omega
    rwa [← Nat.mod_mod_of_dvd _ (show 65536 ∣ 8388608 by decide), Nat.mod_eq_of_lt this] at multiple
  refine ⟨by omega,by omega,sign.1,by omega,?_⟩
  unfold aligned mant32
  split_ifs <;> omega

theorem storedBound {w} (ok : SafeCast w) :
    |word32 (stored w) - word32 w| ≤ rel16 * |word32 w| + floor16 := by
  obtain ⟨_,_,sgn,inc,up,down⟩ := alignedBound ok
  let u := unit32 (exp32 w)
  let sign : ℝ := if w < 2147483648 then 1 else -1
  have pos : 0 ≤ u := (zpow_pos (by norm_num) _).le
  have absSign : |sign| = 1 := by unfold sign; split <;> simp
  have eq : word32 (stored w) = sign * (aligned w : ℝ) * u := by
    unfold word32 aligned
    rw [if_congr sgn rfl rfl]
    change sign * _ * _ = _
    rcases inc with same|step
    · rw [ite_eq_left same]
      simp only [unit32,u,same,mul_one]
    · rw [ite_eq_right (by omega)]
      simp only [unit32,u,step,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      rw [show (↑(max 1 (exp32 w)) : ℤ) + 1 - 150 = ↑(max 1 (exp32 w)) - 150 + 1 by omega,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      ring
  have delta : |(aligned w : ℝ) - mant32 w| ≤ 32768 := by
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      exact_mod_cast down
    · rw [sub_le_iff_le_add']
      exact_mod_cast up
  rw [eq]
  change |sign * (aligned w : ℝ) * u - sign * (mant32 w : ℝ) * u| ≤
    rel16 * |sign * (mant32 w : ℝ) * u| + floor16
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,absSign,one_mul,abs_of_nonneg pos,
    abs_mul,abs_mul,absSign,one_mul,abs_of_nonneg pos,abs_of_nonneg (Nat.cast_nonneg (mant32 w) : (0:ℝ) ≤ _)]
  apply (mul_le_mul_of_nonneg_right delta pos).trans
  have rp : (0:ℝ) ≤ rel16 := (zpow_pos (by norm_num) _).le
  have fp : (0:ℝ) ≤ floor16 := (zpow_pos (by norm_num) _).le
  by_cases zero : exp32 w = 0
  · apply le_add_of_nonneg_of_le (mul_nonneg rp (mul_nonneg (Nat.cast_nonneg _) pos))
    norm_num [u,unit32,zero,floor16,FloatFormat.bf16,FloatFormat.emin,FloatFormat.p]
  · have lo : (8388608:ℝ) ≤ mant32 w := by
      exact_mod_cast (show 8388608 ≤ mant32 w by simp [mant32,zero])
    apply le_add_of_le_of_nonneg _ fp
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pos
    exact le_trans (by norm_num [rel16,FloatFormat.bf16,FloatFormat.p] :
      (32768:ℝ) ≤ rel16 * 8388608) (mul_le_mul_of_nonneg_left lo rp)

#print axioms storedBound

end Hcu.Masked.Packet
end
