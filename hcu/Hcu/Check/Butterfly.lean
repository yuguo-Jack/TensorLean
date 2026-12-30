import Std

namespace Hcu.Butterfly

-- The order preserves the actual tree. Each new exchange doubles the
-- number of lanes contributing to the register in the consumer lane.
def sources : List Nat → Nat → List Nat
  | [], lane => [lane]
  | mask::rest, lane => sources rest lane ++ sources rest (lane ^^^ mask)

def good (masks : List Nat) : Bool :=
  masks == [4,2,1] &&
    (List.range 64).all fun lane => (masks.all fun m => (lane ^^^ m) < 64) &&
      decide ((sources masks.reverse lane).Perm ((List.range 8).map (fun j => lane/8*8+j)))

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem shape : good [4,2,1] = true := by decide +kernel

theorem covered {ms : List Nat} (ok : good ms = true) (lane : Nat) (h : lane < 64) :
    ms = [4,2,1] ∧ (∀ m ∈ ms, (lane ^^^ m) < 64) ∧
    (sources ms.reverse lane).Perm ((List.range 8).map fun j => lane/8*8+j) := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at ok
  have ⟨a,b⟩ := ok.2 lane h
  exact ⟨ok.1,a,b⟩

-- A vector load carries eight halves. The second matrix's four
-- row fragments are loaded after those of the first matrix.
abbrev Fragment := Nat × Nat × List (Nat × Nat)

def expected (width row : Nat) : List (Nat × Nat) :=
  (List.range width).map fun k => (row*width+k,(row+4)*width+k)

def Valid (f : Fragment) : Prop :=
  (f.1 = 8 ∨ f.1 = 16) ∧ f.2.1 < 4 ∧ f.2.2.Perm (expected f.1 f.2.1)

instance (f : Fragment) : Decidable (Valid f) := by unfold Valid; infer_instance

end Hcu.Butterfly
