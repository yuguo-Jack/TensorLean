import Hcu.ISA.Tile
import Hcu.Sem.MmacLayout

namespace Hcu.Tile32
open Mmac16

def standard : Plan :=
  let lo := Expr.mask .tid 15
  let row := Expr.merge (.mask (.shr .tid 2) 16) lo
  let hi := Expr.mask (.shr .tid 3) 16
  let col := Expr.merge hi lo
  let part := Expr.mask (.shr .tid 4) 3
  ⟨.merge (.shl row 5) (.shl part 3),
   .merge (.shl col 5) (.shl part 3),
   .merge (.shl (.merge hi part) 7) (.shl row 2),
   [(0,0),(1,512),(2,1024),(3,1536)]⟩

def thread (w s : Nat) := 64*w + s/4
def row (w s : Nat) := 16*(w%2) + rc s
def column (w s : Nat) := 16*(w/2) + col s

def loadIndex (e : Expr) (w s : Nat) := e.eval (thread w s) / 2 + s%4
def dest (p : Plan) (w s : Nat) :=
  p.base.eval (thread w s) + (p.stores[s%4]?.getD (4,0)).2

set_option maxHeartbeats 4000000 in
private theorem offsets : ∀ i : Fin 256,
    standard.a.eval i.val = 32*(16*(i.val/64%2) + i.val%16) + 8*(i.val/16%4) ∧
    standard.b.eval i.val = 32*(16*(i.val/128) + i.val%16) + 8*(i.val/16%4) ∧
    standard.base.eval i.val = 4*(16*(i.val/64%2) + i.val%16) +
      128*(16*(i.val/128) + i.val/16%4) := by decide +kernel

theorem addresses {w s : Nat} (hw : w < 4) (hs : s < 256) :
    loadIndex standard.a w s = 16*row w s + inner s ∧
    loadIndex standard.b w s = 16*(16*(w/2) + rc s) + inner s ∧
    dest standard w s = 4*(row w s + 32*column w s) ∧
    standard.a.eval (thread w s) + 8 ≤ 1024 ∧
    standard.b.eval (thread w s) + 8 ≤ 1024 ∧ dest standard w s + 4 ≤ 4096 := by
  have stores : ∀ i : Fin 4, (standard.stores[i.val]?.getD (4,0)) = (i.val,512*i.val) := by decide
  have st : (standard.stores[s%4]?.getD (4,0)) = (s%4,512*(s%4)) :=
    stores ⟨s%4,by omega⟩
  obtain ⟨ha,hb,hd⟩ := offsets ⟨thread w s, by unfold thread; omega⟩
  dsimp only at ha hb hd
  simp only [loadIndex, dest, ha, hb, hd, st, row, column, rc, inner, col]
  clear ha hb hd
  have t64 : thread w s / 64 = w := by unfold thread; omega
  have t128 : thread w s / 128 = w / 2 := by unfold thread; omega
  have t16 : thread w s / 16 = 4*w + s/64 := by
    unfold thread
    have h : s/4/16 = s/64 := by rw [Nat.div_div_eq_div_mul]
    omega
  have tmod : thread w s % 16 = s/4%16 := by simp [thread, Nat.add_mod, Nat.mul_mod]
  rw [t64,t128,t16,tmod]
  omega

set_option maxHeartbeats 4000000 in
theorem cover {i j : Nat} (hi : i < 32) (hj : j < 32) :
    ∃ w s, w < 4 ∧ s < 256 ∧ row w s = i ∧ column w s = j ∧
      ∀ u t, u < 4 → t < 256 → dest standard u t = 4*(i+32*j) → u = w ∧ t = s := by
  have inv : ∀ a b : Fin 32,
      let w := a.val/16 + 2*(b.val/16)
      let s := outputSlot (a.val%16) (b.val%16)
      w < 4 ∧ s < 256 ∧ row w s = a.val ∧ column w s = b.val := by decide +kernel
  have rev : ∀ a : Fin 4, ∀ b : Fin 256,
      let r := row a.val b.val
      let c := column a.val b.val
      r < 32 ∧ c < 32 ∧ a.val = r/16 + 2*(c/16) ∧ b.val = outputSlot (r%16) (c%16) := by
    decide +kernel
  obtain ⟨hw,hs,hr,hc⟩ := inv ⟨i,hi⟩ ⟨j,hj⟩
  refine ⟨_,_,hw,hs,hr,hc,?_⟩
  intro u t hu ht eq
  rw [(addresses hu ht).2.2.1] at eq
  obtain ⟨r,c,eu,et⟩ := rev ⟨u,hu⟩ ⟨t,ht⟩
  dsimp only at r c eu et ⊢
  rw [← show row u t = i by omega, ← show column u t = j by omega]
  exact ⟨eu,et⟩

-- Raw BF16 elements are already interpreted as mathematical integers here.
-- A is row-major and B is column-major. Each wave loads 64 pairs of dwords.
abbrev Buffer := Nat → Int

def execute (p : Plan) (a b : Buffer) (w s : Nat) : Int :=
  packed (fun q => a (loadIndex p.a w q)) (fun q => b (loadIndex p.b w q)) (fun _ => 0) s

def dot (a b : Buffer) (i j : Nat) : Int :=
  ((List.range 16).map (fun k => a (16*i+k) * b (16*j+k))).sum

theorem values (a b : Buffer) {w s : Nat} (hw : w < 4) (hs : s < 256) :
    execute standard a b w s = dot a b (row w s) (column w s) := by
  unfold execute packed dot
  simp only [Int.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have ha := input_inverse (all_slots hs).1 (List.mem_range.mp hk)
  have hb := input_inverse (all_slots hs).2.2.1 (List.mem_range.mp hk)
  dsimp only [row, column]
  rw [(addresses hw ha.1).1, (addresses hw hb.1).2.1]
  unfold row
  rw [ha.2.1,ha.2.2,hb.2.1,hb.2.2]

def Correct (words : List Nat) : Prop :=
  ∃ p, lift words = some p ∧ p.stores = [(0,0),(1,512),(2,1024),(3,1536)] ∧
    (∀ w s, w < 4 → s < 256 →
      p.a.eval (thread w s) + 8 ≤ 1024 ∧ p.b.eval (thread w s) + 8 ≤ 1024 ∧
      dest p w s + 4 ≤ 4096) ∧
    ∀ (a b : Buffer) (i j : Nat), i < 32 → j < 32 →
      ∃ w s, w < 4 ∧ s < 256 ∧ dest p w s = 4*(i+32*j) ∧
        execute p a b w s = dot a b i j ∧
        ∀ u t, u < 4 → t < 256 → dest p u t = 4*(i+32*j) → u = w ∧ t = s

theorem checked {words : List Nat} (h : lift words = some standard) : Correct words := by
  refine ⟨standard,h,rfl,fun _ _ hw hs => (addresses hw hs).2.2.2,?_⟩
  intro a b i j hi hj
  obtain ⟨w,s,hw,hs,r,c,one⟩ := cover hi hj
  refine ⟨w,s,hw,hs,?_,?_,one⟩
  · rw [(addresses hw hs).2.2.1,r,c]
  · rw [values a b hw hs,r,c]

end Hcu.Tile32

namespace Hcu.Tile32

-- Distinguish a successfully decoded wrong store schedule from an
-- unsupported operand. The claim refuted here is the profile including
-- byte displacement and source component, not arbitrary GEMM semantics.
def badStores (words : List Nat) : Bool :=
  match lift words with
  | none => false
  | some p => decide (p.stores ≠ standard.stores)

theorem refute {words : List Nat} (h : badStores words = true) : ¬ Correct words := by
  rintro ⟨p,run,stores,_⟩
  unfold badStores at h
  rw [run] at h
  have wrong : p.stores ≠ standard.stores := of_decide_eq_true h
  exact wrong stores

end Hcu.Tile32
