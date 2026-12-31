-- After WideDot.lean. Each node is a rounding site. An FMA has a single
-- site, even though it contributes both a product and an addition.
noncomputable section
namespace Hcu.Attention.DotTree
open Hcu.Butterfly Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

inductive Expr where
  | mul (pc a b : ℕ)
  | fma (pc a b : ℕ) (acc : Expr)
  | add (pc : ℕ) (x y : Expr)
  deriving Inhabited, Repr

def terms : Expr → List (ℕ × ℕ)
  | .mul _ a b => [(a,b)]
  | .fma _ a b x => (a,b) :: terms x
  | .add _ x y => terms x ++ terms y

def before (limit : ℕ) : Expr → Bool
  | .mul pc _ _ => pc < limit
  | .fma pc _ _ x => pc < limit && before pc x
  | .add pc x y => pc < limit && before pc x && before pc y

abbrev Trees := ℕ → Expr
def matchesPairs (ps : Delta.Pairs) (trees : Trees) (roots : ℕ → ℕ) :=
  (List.range 4).all fun j => before (roots j) (trees j) && terms (trees j) == ps j

abbrev Term := ℕ × ℕ → ℝ
abbrev Round := ℕ → ℝ → ℝ

def eval (f : Term) (op : Round) : Expr → ℝ
  | .mul pc a b => op pc (f (a,b))
  | .fma pc a b x => op pc (f (a,b) + eval f op x)
  | .add pc x y => op pc (eval f op x + eval f op y)

def cost (e : ℕ → ℝ) : Expr → ℝ
  | .mul pc _ _ => e pc
  | .fma pc _ _ x => cost e x + e pc
  | .add pc x y => (cost e x + cost e y) + e pc

def localError (f : Term) (op : Round) (e : ℕ → ℝ) : Expr → Prop
  | .mul pc a b => |op pc (f (a,b)) - f (a,b)| ≤ e pc
  | .fma pc a b x =>
    let v := f (a,b) + eval f op x
    localError f op e x ∧ |op pc v - v| ≤ e pc
  | .add pc x y =>
    let v := eval f op x + eval f op y
    localError f op e x ∧ localError f op e y ∧ |op pc v - v| ≤ e pc

theorem error {f op e t} (ok : localError f op e t) :
    |eval f op t - ((terms t).map f).sum| ≤ cost e t := by
  induction t with
  | mul pc a b => simpa [eval,terms,cost] using (show |op pc (f (a,b)) - f (a,b)| ≤ e pc from ok)
  | fma pc a b x ih =>
    simp only [localError] at ok
    simp only [eval,terms,cost,List.map_cons,List.sum_cons]
    refine (Fold.propagate _ (f (a,b)+eval f op x) _ (cost e x) ?_).trans (add_le_add le_rfl ok.2)
    rw [add_sub_add_left_eq_sub]
    exact ih ok.1
  | add pc x y ix iy =>
    simp only [localError] at ok
    simp only [eval,terms,cost,List.map_append,List.sum_append]
    refine (Fold.propagate _ (eval f op x+eval f op y) _ (cost e x + cost e y) ?_).trans
      (add_le_add le_rfl ok.2.2)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ix ok.1) (iy ok.2.1))

def Stages (x : Fold.Reduction) (b : Fold.RoundCost) :=
  Fold.near x.x4 (exchange 4 x.lane) b.x4 ∧
  Fold.near x.x2 (exchange 2 x.x4) b.x2 ∧ Fold.near x.x1 (exchange 1 x.x2) b.x1

def Computed (tr : Expr) (f : Fin 8 → Term) (x : Fold.Reduction) (b : Fold.RoundCost) :=
  (∀ l, ∃ op e, localError (f l) op e tr ∧ x.lane l = eval (f l) op tr ∧
    cost e tr ≤ b.lane l) ∧ Stages x b

theorem rounded {ps trees roots j f x b} (yes : matchesPairs ps trees roots = true)
    (hj : j < 4) (ok : Computed (trees j) f x b) :
    Fold.Rounded x b (fun l => ((ps j).map (f l)).sum) := by
  simp only [matchesPairs,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at yes
  refine ⟨?_,ok.2⟩
  intro l
  obtain ⟨op,e,h,hx,hb⟩ := ok.1 l
  rw [hx,← (yes j hj).2]
  exact (error h).trans hb

def Fit (ps : Delta.Pairs) (trees : Trees) :=
  ∀ j, j < 4 → ∀ f x b, Computed (trees j) f x b →
    Fold.Rounded x b (fun l => ((ps j).map (f l)).sum)

theorem fit {ps trees roots} (yes : matchesPairs ps trees roots = true) : Fit ps trees :=
  fun _ hj _ _ _ ok => rounded yes hj ok

def WideFit (c : Array Delta.Inst) (trees : Trees) :=
  ∀ (a : flash_bwd_dot_do_o_kernel_In ℝ 1 2 128 (fun _ => 129))
    (r : Fin 129) (h : Fin 2) (x : Fold.Reduction) (b : Fold.RoundCost),
    let f : Fin 8 → Term := fun l p =>
      a.dout 0 r h (Wide.column (l,⟨p.1%16,by omega⟩)) *
      a.o 0 r h (Wide.column (l,⟨p.2%16,by omega⟩))
    Computed (trees (Wide.stripe r)) f x b →
    Wide.Written c h r ∧
    |x.x1 0 - ((flash_bwd_dot_do_o_kernel_spec 1 2 128 (fun _ => 129) false).f_math 0 a).dsoftmax_sum 0 h r|
      ≤ Fold.roundCost b

theorem wideFit {c ps trees} (ok : Wide.Checked c ps) (linked : Fit ps trees) :
    WideFit c trees := by
  intro a r h x b f eval0
  obtain ⟨w,_,hv⟩ := Wide.value ok a 0 r h false
  refine ⟨w,?_⟩
  rw [← hv]
  exact Fold.tree_error (linked (Wide.stripe r) (by unfold Wide.stripe; omega) f x b eval0)

#print axioms Hcu.Attention.DotTree.fit
#print axioms Hcu.Attention.DotTree.wideFit
end Hcu.Attention.DotTree
end
