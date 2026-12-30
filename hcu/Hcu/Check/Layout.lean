import Std

namespace Hcu.Layout

def stride (m : Nat) := (m+3)/4*4
def linear (cols r c : Nat) := r*cols+c

-- Both padded tensor rows and dense rows admit this inverse. Recover
-- the group by applying it a second time to the quotient.
theorem inverse {cols r c : Nat} (valid : c < cols) :
    linear cols r c / cols = r ∧ linear cols r c % cols = c := by
  unfold linear
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt valid,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt valid]
  exact ⟨rfl,rfl⟩

theorem padded {m r j g n : Nat} (hr : r < m) (hj : j < n) :
    let p := linear (stride m) (linear n g j) r
    p / stride m / n = g ∧ p / stride m % n = j ∧ p % stride m = r ∧
    p < (g+1)*n*stride m := by
  have h := inverse (r := linear n g j) (show r < stride m by unfold stride; omega)
  dsimp only
  rw [h.1,h.2]
  obtain ⟨a,b⟩ := inverse (r := g) hj
  refine ⟨a,b,rfl,?_⟩
  have c : linear n g j + 1 ≤ (g+1)*n := by unfold linear; rw [Nat.add_mul]; omega
  have bnd := Nat.mul_le_mul_right (stride m) c
  rw [Nat.add_mul,Nat.one_mul] at bnd
  have bound : r < stride m := by unfold stride; omega
  unfold linear at *
  omega

def pack4 (f : Nat → Nat) (j : Nat) :=
  f (4*j) + 256*f (4*j+1) + 65536*f (4*j+2) + 16777216*f (4*j+3)

def unpack (w i : Nat) := w / 256^(i%4) % 256

theorem recover (f : Nat → Nat) (range : ∀ i, f i < 256) (k : Nat) :
    pack4 f (k/4) < 2^32 ∧ unpack (pack4 f (k/4)) k = f k := by
  have a := range (4*(k/4))
  have b := range (4*(k/4)+1)
  have c := range (4*(k/4)+2)
  have d := range (4*(k/4)+3)
  unfold unpack pack4
  refine ⟨by omega,?_⟩
  have cases : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  rcases cases with h|h|h|h
  · rw [h,show 4*(k/4) = k by omega]
    have := range k
    omega
  · rw [h,show 4*(k/4)+1 = k by omega]
    have := range k
    omega
  · rw [h,show 4*(k/4)+2 = k by omega]
    have := range k
    omega
  · rw [h,show 4*(k/4)+3 = k by omega]
    have := range k
    omega

def field (bits : Nat) := bits/2^23%256

theorem exponent (code : Nat) (lo : 1 ≤ code) (hi : code ≤ 254) :
    code*2^23 < 2^31 ∧ field (code*2^23) = code ∧
    -126 ≤ (code : Int)-127 ∧ (code : Int)-127 ≤ 127 := by
  unfold field
  omega

end Hcu.Layout
