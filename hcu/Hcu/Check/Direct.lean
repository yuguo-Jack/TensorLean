import Hcu.Check.Accumulator

namespace Hcu.Attention.Direct
open Raw WidePack CausalFlow DynamicChain

def identifies (pc r : Nat) (q : Chain) :=
  match q.steps with
  | [] => false
  | s::ss =>
    let t := last s ss
    !q.transposed && ss.length == 7 && t.pc == pc && t.dst ≤ r && r < t.dst+4

def accepts (qs : List Chain) (fs : List Flow) :=
  fs.all fun f => f.mul == 0 || qs.any (identifies f.dpPC f.dp)

def Source (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) (qs : List Chain)
    (fs : List Flow) (view : Accumulator.View) (pc r : Nat) :=
  ∃ q ∈ qs, ∃ s ss d, q.steps = s::ss ∧ q.transposed = false ∧ ss.length = 7 ∧
    d < 4 ∧ (last s ss).pc = pc ∧ (last s ss).dst + d = r ∧
    ∀ x, Accumulator.Path g view false pc x →
    ∃ y tail, DynamicChain.Trace c true g s ss x y tail ∧
      Accumulator.Derives c true g l qs fs false y (256+s.c+d) [] ∧
      ∀ {α : Type} {v : Wave α} {a : Accumulator.Scalar α} {o : Ops α} {mac : Mac α} {z : α},
        Accumulator.Local c true g l v a o mac z → ∀ lane, lane < 64 →
          (stream v lane d ((s,y)::tail)).length = 128 ∧
          v lane (pc::x) r 2 = ((s,y)::tail).foldl (issueAt v mac lane d) z

variable {c : Code} {g : Sync.Graph} {l : Reconverge.Labels} {qs : List Chain}
    {fs : List Flow} {view : Accumulator.View} {pc r : Nat}

theorem resolve (whole : Accumulator.Whole c true g l view qs fs)
    (hit : qs.any (identifies pc r) = true) : Source c g l qs fs view pc r := by
  obtain ⟨q,hq,matchOK⟩ := List.any_eq_true.mp hit
  cases h : q.steps with
  | nil => simp [identifies,h] at matchOK
  | cons s ss =>
    simp only [identifies,h,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at matchOK
    obtain ⟨⟨⟨⟨direct,len⟩,atpc⟩,lower⟩,upper⟩ := matchOK
    let d := r-(last s ss).dst
    have small : d < 4 := by unfold d; omega
    have eq : (last s ss).dst+d = r := Nat.add_sub_of_le lower
    refine ⟨q,hq,s,ss,d,h,direct,len,small,atpc,eq,?_⟩
    intro x p
    rw [← atpc] at p
    obtain ⟨y,tail,tr,_,parts⟩ := whole q hq s ss h x p
    obtain ⟨es,derives,empty,apply⟩ := parts d small
    rw [empty direct] at apply derives
    rw [direct] at derives
    refine ⟨y,tail,tr,derives,?_⟩
    intro α v a o mac z sem lane valid
    have sz : tail.length = 7 := by simpa [← tr.1] using len
    refine ⟨by rw [count,List.length_cons,sz],?_⟩
    have eval := apply sem lane valid
    rw [eq,atpc] at eval
    exact eval

def Checked (c : Code) (l : Reconverge.Labels) (view : Accumulator.View)
    (qs : List Chain) (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, f.mul ≠ 0 → Source c g l qs fs view f.dpPC f.dp

theorem certify (whole : Accumulator.Certified c true l view qs fs) (ok : accepts qs fs = true) :
    Checked c l view qs fs := by
  obtain ⟨g,hg,_,all⟩ := whole
  intro g' h f mem reg
  rw [hg] at h
  cases h
  have test := List.all_eq_true.mp ok f mem
  exact resolve all ((Bool.or_eq_true ..).mp test |>.resolve_left (by simpa using reg))

#print axioms certify
end Hcu.Attention.Direct
