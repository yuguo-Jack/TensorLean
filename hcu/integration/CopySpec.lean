import Spec.SpecDefinition
import Spec.Attribute
import Hcu.Reconstruct.Commit

/-!
Optional adapter built against TensorLean's actual Spec library. The core checker
stays independent of the PTX dependency graph. No PTX launch/warp assumptions.
-/
namespace Hcu.Copy.Upstream
open Spec

abbrev Buffer (cap : Nat) := Tensor (BitVec 32) [cap]

structure Inputs (cap : Nat) where
  x : Buffer cap
  y : Buffer cap

@[kernel "copy_words" in "examples/copy/copy.hip"]
def copySpec (cap n : Nat) : KernelSpec (Inputs cap) (Buffer cap) where
  Pre := fun _ _ => n ≤ cap
  f_math := fun _ inputs i => if i.val < n then inputs.x i else inputs.y i

def view (cap ptr : Nat) (m : Memory) : Buffer cap :=
  fun i => m (ptr + 4*i.val)

/-- Every store order produces the TensorLean value, including the protected tail. -/
theorem refines {p : List Nat} {cap n x y : Nat} (checked : Verified p cap n)
    (layout : Hcu.Copy.Layout cap x y) (m : Memory) (order : List Move)
    (perm : order.Perm (moves n x y)) :
    let inputs : Inputs cap := ⟨view cap x m, view cap y m⟩
    (copySpec cap n).Pre () inputs ∧
    view cap y (finish order m) = (copySpec cap n).f_math () inputs := by
  refine ⟨checked.length, ?_⟩
  have post := checked.anyOrder x y layout m order perm
  funext i
  change finish order m (y + 4*i.val) =
    if i.val < n then m (x + 4*i.val) else m (y + 4*i.val)
  split
  · exact post.1 i.val (by assumption)
  · exact post.2.1 i.val (by omega) i.isLt

#print axioms refines
end Hcu.Copy.Upstream
