import Spec.SpecDefinition
import Spec.Attribute
import Hcu.Check.Tile
import Hcu.Check.PingPong

namespace Hcu.Tile32.Upstream
open Spec

structure Inputs where
  a : Tensor Int [32,16]
  b : Tensor Int [16,32]

def aView (x : Inputs) (p : Nat) : Int :=
  x.a ⟨p/16%32,by omega⟩ ⟨p%16,by omega⟩
def bView (x : Inputs) (p : Nat) : Int :=
  x.b ⟨p%16,by omega⟩ ⟨p/16%32,by omega⟩

@[kernel "tile" in "examples/tile/tile.hip"]
def spec : KernelSpec Inputs (Tensor Int [32,32]) where
  f_math := fun _ x i j =>
    ((List.range 16).map fun k =>
      x.a i ⟨k%16,by omega⟩ * x.b ⟨k%16,by omega⟩ j).sum

theorem refines {p : List Nat} (ok : Correct p) :
    ∃ plan, lift p = some plan ∧ ∀ (x : Inputs) (i j : Fin 32),
      ∃ w s, w < 4 ∧ s < 256 ∧ dest plan w s = 4*(i.val+32*j.val) ∧
        execute plan (aView x) (bView x) w s = spec.f_math () x i j ∧
        ∀ u t, u < 4 → t < 256 → dest plan u t = 4*(i.val+32*j.val) → u = w ∧ t = s := by
  obtain ⟨plan,code,_,_,values⟩ := ok
  refine ⟨plan,code,?_⟩
  intro x i j
  obtain ⟨w,s,hw,hs,write,eq,one⟩ :=
    values (aView x) (bView x) i.val j.val i.isLt j.isLt
  refine ⟨w,s,hw,hs,write,?_,one⟩
  rw [eq]
  simp only [spec, dot]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have h := List.mem_range.mp hk
  dsimp only [aView,bView]
  have norm : ∀ r : Fin 32, (16*r.val+k)/16%32 = r.val ∧ (16*r.val+k)%16 = k%16 := by
    intro r
    omega
  simp only [(norm i).1,(norm i).2,(norm j).1,(norm j).2]

end Hcu.Tile32.Upstream

namespace Hcu.PingPong.Upstream
open Spec

abbrev Buffer (n : Nat) := Tensor (BitVec 32) [n,64]

@[kernel "pingpong" in "examples/lds/pingpong.hip"]
def spec (n : Nat) : KernelSpec (Buffer n) (Buffer n) where
  Pre := fun _ _ => n ≤ 2^26
  f_math := fun _ x g i => x g ⟨(i.val+1)%64,by omega⟩

-- The memory law supplies the bytes from the latest same-address write.
-- Source uniqueness is proved from the actual paths and this clock.
theorem refines {p : List Nat} (ok : Correct p) {n : Nat}
    (x : Buffer n) (valid : (spec n).Pre () x) (t : Clock p n)
    (g : Fin n) (i : Fin 64) :
    ∃ s : Schedule n, s.write = t.write ∧ s.gate = t.gate ∧
      s.read g.val = (if g.val+1 = n then t.atOp true g.val .readLast
                      else t.atOp true (g.val+1) .readPrev) ∧
      ∀ (w : Fin n) (j : Fin 64), Reads s g.val i.val w.val j.val →
        x w j = (spec n).f_math () x g i := by
  obtain ⟨s,wr,gate,rd,_,orig,_⟩ := (ok.2 n valid).2.2.2 g.val i.val g.isLt i.isLt |>.2.2.2.2 t
  refine ⟨s,wr,gate,rd,?_⟩
  intro w j h
  obtain ⟨a,b⟩ := (orig _ _).mp h
  have eq : w = g := Fin.ext a
  have eq' : j = ⟨(i.val+1)%64,by omega⟩ := Fin.ext b
  rw [eq, eq']
  rfl

end Hcu.PingPong.Upstream
