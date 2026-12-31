noncomputable section
namespace Hcu.Masked.Packet
-- Decode a finite FP32 word. BF16 is embedded by concatenating 16
-- zero low bits. Signed zeros coincide in the real-valued error bound.
def exp32 (w : ℕ) := w / 8388608 % 256
def mant32 (w : ℕ) := w % 8388608 + if exp32 w = 0 then 0 else 8388608
def unit32 (e : ℕ) : ℝ := 2 ^ ((max 1 e : ℕ) - (150 : ℤ))
def word32 (w : ℕ) := (if w < 2147483648 then (1:ℝ) else -1) *
    (mant32 w : ℝ) * unit32 (exp32 w)
end Hcu.Masked.Packet
end
