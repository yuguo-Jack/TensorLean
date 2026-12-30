import Hcu.Check.Store

/-!
Link a physical store packet to the MMAC destination in each of the four
32-issue groups. This is a register and coordinate theorem, conditional on
the address and accumulator contents at the entrance of the store window.
-/
namespace Hcu.Masked.Writeback
open Store Hcu.Reduction Hcu.Mmac16

-- j is the store window. Its four words contain interleaved columns.
def source (j i d : Nat) := start j + i + 4 * (1-d)
def issue (g j d h : Nat) := 32*g + 4*j + 2*d + h

theorem routing {w l j i d g h : Nat}
    (_hw : w < 4) (hl : l < 64) (hj : j < 8) (hi : i < 4)
    (hd : d < 2) (hg : g < 4) (hh : h < 2) :
    let t := issue g j d h
    let s := 4*l+i
    t < 128 ∧ s < 256 ∧ accum t + i = source j i d ∧
    (row t s, column w t s) = dst w (j/2) (j%2) l (2*i+d) ∧
    ∀ a b, a < 128 → b < 4 → accum a + b = source j i d →
      b = i ∧ a = issue (a/32) j d (a%2) := by
  simp only [accum, source, start, issue, row, column, rc, dst, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, ⟨by omega,by omega⟩,?_⟩
  intro a b ha hb he
  constructor <;> omega

-- A lane writes two adjacent BF16 elements in each word. The register
-- that supplies either half is the same one updated in every K group.
def Linked (ws : List Nat) (small : Bool) : Prop :=
  ∀ w l j i, w < 4 → l < 64 → j < 8 → i < 4 →
    ∃ e, (project ws small j).bind (fun xs => xs[i]?) = some e ∧
    (∀ reg : Nat → Nat, (∀ r, 1 ≤ r → r ≤ 64 → reg r < 0xff800000) →
      ∀ valid : Bool, eval reg valid e =
        half reg valid (source j i 0) + 65536 * half reg valid (source j i 1)) ∧
    ∀ d, d < 2 →
      (∀ g h, g < 4 → h < 2 →
        let t := issue g j d h
        let s := 4*l+i
        t < 128 ∧ s < 256 ∧ accum t + i = source j i d ∧
        (row t s, column w t s) = dst w (j/2) (j%2) l (2*i+d)) ∧
      ∀ a b, a < 128 → b < 4 → accum a + b = source j i d →
        b = i ∧ a = issue (a/32) j d (a%2)

theorem link {ws small} (ok : Correct ws small) : Linked ws small := by
  intro w l j i hw hl hj hi
  obtain ⟨e,p,v⟩ := ok.2 j hj i hi
  refine ⟨e,p,v,?_⟩
  intro d hd
  refine ⟨?_,(routing hw hl hj hi hd (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1)).2.2.2.2⟩
  intro g h hg hh
  obtain ⟨a,b,c,f,_⟩ := routing hw hl hj hi hd hg hh
  exact ⟨a,b,c,f⟩

-- Starting from an output coordinate, recover the packet, the half and
-- every contributing MMAC. No bound on the number of valid rows is needed.
def Covers (ws : List Nat) (small : Bool) : Prop :=
  ∀ r c, r < 64 → c < 256 →
    ∃ w l j i d e, w < 4 ∧ l < 64 ∧ j < 8 ∧ i < 4 ∧ d < 2 ∧
      (project ws small j).bind (fun xs => xs[i]?) = some e ∧
      dst w (j/2) (j%2) l (2*i+d) = (r,c) ∧
      (∀ a b k u v, a < 4 → b < 64 → k < 8 → u < 4 → v < 2 →
        dst a (k/2) (k%2) b (2*u+v) = (r,c) → (a,b,k,u,v) = (w,l,j,i,d)) ∧
      ∀ g h, g < 4 → h < 2 →
        let t := issue g j d h
        let s := 4*l+i
        accum t + i = source j i d ∧ (row t s, column w t s) = (r,c)

theorem covers {ws small} (ok : Linked ws small) : Covers ws small := by
  intro r c hr hc
  obtain ⟨w,m,p,l,z,hw,hm,hp,hl,hz,target,uniq⟩ := owner hr hc
  let j := 2*m+p
  have jm : j/2 = m := by unfold j; omega
  have jp : j%2 = p := by unfold j; omega
  have hj : j < 8 := by unfold j; omega
  have back : 2*(z/2)+z%2 = z := by omega
  have addr : dst w (j/2) (j%2) l (2*(z/2)+z%2) = (r,c) := by
    rw [jm,jp,back,target]
  obtain ⟨e,proj,_,both⟩ := ok w l j (z/2) hw hl hj (by omega)
  refine ⟨w,l,j,z/2,z%2,e,hw,hl,hj,by omega,by omega,proj,addr,?_,?_⟩
  · intro a b k u v ha hb hk hu hv h
    have eq := uniq a (k/2) (k%2) b (2*u+v) ha (by omega) (by omega) hb (by omega) h
    simp only [Prod.mk.injEq] at eq ⊢
    omega
  intro g h hg hh
  obtain ⟨_,_,reg,pair⟩ := (both (z%2) (by omega)).1 g h hg hh
  exact ⟨reg,pair.trans addr⟩

theorem certify {ws small} (ok : Store.check ws small = true) :
    Store.Correct ws small ∧ Linked ws small ∧ Covers ws small := by
  have pr := Store.certify ok
  have assoc := link pr
  exact ⟨pr, assoc, covers assoc⟩

end Hcu.Masked.Writeback
