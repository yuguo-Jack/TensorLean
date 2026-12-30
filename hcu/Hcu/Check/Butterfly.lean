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

end Hcu.Butterfly
