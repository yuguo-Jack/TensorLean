-- Elaborated after Chain.lean. The input to dot is now the rounded
-- forward row. No independent premise about the final Delta is needed.
noncomputable section
namespace Hcu.Attention.Fold
open Output Spec Finset Hcu.Butterfly
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

abbrev Eight := Fin 8 → ℝ

structure Reduction where
  lane : Eight
  x4 : Eight
  x2 : Eight
  x1 : Eight

structure RoundCost where
  lane : Eight
  x4 : Eight
  x2 : Eight
  x1 : Eight

def near (x y b : Eight) := ∀ l, |x l - y l| ≤ b l

def Rounded (x : Reduction) (b : RoundCost) (parts : Eight) :=
  near x.lane parts b.lane ∧ near x.x4 (exchange 4 x.lane) b.x4 ∧
    near x.x2 (exchange 2 x.x4) b.x2 ∧ near x.x1 (exchange 1 x.x2) b.x1

def roundCost (b : RoundCost) : ℝ :=
  (exchange 1 (exchange 2 (exchange 4 b.lane + b.x4) + b.x2) + b.x1) 0

theorem exchange_error {x y b z extra : Eight} {mask : ℕ}
    (prev : near x y b) (rounded : near z (exchange mask x) extra) :
    near z (exchange mask y) (exchange mask b + extra) := by
  intro l
  have e : |exchange mask x l - exchange mask y l| ≤ exchange mask b l := by
    unfold exchange
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (prev l) (prev _))
  exact (propagate _ _ _ _ e).trans (add_le_add le_rfl (rounded l))

theorem tree_error {x b parts} (ok : Rounded x b parts) :
    |x.x1 0 - exchange 1 (exchange 2 (exchange 4 parts)) 0| ≤ roundCost b :=
  exchange_error (exchange_error (exchange_error ok.1 ok.2.1) ok.2.2.1) ok.2.2.2 0

def routeOf (r : Fin 128) (h : Fin 2) (d : Fin 64) : History.Chain :=
  let s := canonical .out r h d
  History.schedule .out (Entry.firstPC .out s.ver s.j+s.b)

def stored (m : Fin 64 → Device) (r : Fin 128) (h : Fin 2) (d : Fin 64) :=
  result (m d) (routeOf r h d)

def costOf (a : Fwd) (r : Fin 128) (h : Fin 2) (s t : ℝ) (b : Fin 64 → Limits)
    (d : Fin 64) :=
  predict (fw a r h d s t) (b d) (routeOf r h d) 0 0

def laneDot (ps : Delta.Pairs) (r : Fin 128) (g o : Fin 64 → ℝ) : Eight :=
  fun l => ((ps (r.val/32)).map fun ij =>
    g (Delta.column (l,⟨ij.1%8,by omega⟩)) * o (Delta.column (l,⟨ij.2%8,by omega⟩))).sum

def totalCost (g cost : Fin 64 → ℝ) (b : RoundCost) :=
  (∑ d, |g d| * cost d) + roundCost b

-- A local, unscaled dP estimate and a probability estimate are enough
-- to propagate a proven Delta bound through the softmax Jacobian.
def jacCost (p v eP eV eD eLocal : ℝ) :=
  |p| * (eV + eD) + eP * |v| + eLocal

theorem jacobian {p p' v v' δ δ' raw eP eV eD eLocal : ℝ}
    (hp : |p'-p| ≤ eP) (hv : |v'-v| ≤ eV) (hd : |δ'-δ| ≤ eD)
    (hl : |raw-p'*(v'-δ')| ≤ eLocal) :
    |raw - p*(v-δ)| ≤ jacCost p (v'-δ') eP eV eD eLocal := by
  have sub : |(v'-δ')-(v-δ)| ≤ eV + eD := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hv hd)
  have prod : |p'*(v'-δ')-p*(v-δ)| ≤ |p| * (eV + eD) + eP * |v'-δ'| := by
    rw [show p'*(v'-δ')-p*(v-δ) = p*((v'-δ')-(v-δ))+(p'-p)*(v'-δ') by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left sub (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  exact (propagate _ _ _ _ prod).trans (add_le_add le_rfl hl)

def dP (a : Fwd) (dy : Cotangent) (r : Fin 128) (h : Fin 2) (j : Fin 128) :=
  ∑ d : Fin 64, dy 0 r h d * Tensor.repeat_interleave (a.problem 0).v 1 h j d

def Transfer (f : Raw.Code) (p : Dense.Program) (dot : Array Delta.Inst) (ps : Delta.Pairs) :=
  Forward f p ∧ ∀ (a : Fwd) (dy : Cotangent) (r : Fin 128) (h : Fin 2) (s t : ℝ)
    (m : Fin 64 → Device) (b : Fin 64 → Limits) (x : Reduction) (e : RoundCost),
    (∀ d, Within (m d) (fw a r h d s t) (b d) (routeOf r h d) 0 0) →
    Rounded x e (laneDot ps r (dy 0 r h) (stored m r h)) →
    let amount := totalCost (dy 0 r h) (costOf a r h s t b) e
    let bw := back a dy
    Delta.Written dot h r ∧
    |x.x1 0 - bw.dsoftmax_sum 0 h r| ≤ amount ∧
    ∀ (j : Fin 128) (prob val raw ep ev el : ℝ),
      |prob - (bw.PdS 0).2.1 h r j| ≤ ep →
      |val - dP a dy r h j| ≤ ev →
      |raw - prob * (val - x.x1 0)| ≤ el →
      let scale := dscores (bw.problem 0) h r j
      |raw * scale - (bw.PdS 0).2.2 h r j| ≤
        jacCost ((bw.PdS 0).2.1 h r j) (val - x.x1 0) ep ev amount el * |scale|

set_option maxHeartbeats 2200000 in
theorem transfer {f p dot ps} (fw0 : Forward f p) (dc : Delta.Checked dot ps) :
    Transfer f p dot ps := by
  refine ⟨fw0,?_⟩
  intro a dy r h s t m b x e ok rounded amount bw
  have each (d : Fin 64) : |stored m r h d - (y a).o 0 r h d| ≤ costOf a r h s t b d := by
    obtain ⟨_,_,_,_,xs,_,_,_,_,_,_,_,_,_,sched,_,_,lim⟩ :=
      fw0 a r h d s t (fun _ => false)
    rw [sched] at lim
    exact lim (m d) (b d) (ok d)
  let input : DotIn := ⟨(fun _ _ _ => stored m r h),dy,false⟩
  obtain ⟨w,_,ref⟩ := Delta.value dc input 0 r h false
  change exchange 1 (exchange 2 (exchange 4 (laneDot ps r (dy 0 r h) (stored m r h)))) 0 =
    ∑ d, dy 0 r h d * stored m r h d at ref
  have err := tree_error rounded
  rw [ref] at err
  have base : |(∑ d, dy 0 r h d * stored m r h d) - bw.dsoftmax_sum 0 h r| ≤
      ∑ d, |dy 0 r h d| * costOf a r h s t b d := by
    change |(∑ d, dy 0 r h d * stored m r h d) - ∑ d, dy 0 r h d * (y a).o 0 r h d| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (each d) (abs_nonneg _)
  have bound : |x.x1 0 - bw.dsoftmax_sum 0 h r| ≤ amount :=
    (propagate _ _ _ _ base).trans (add_le_add le_rfl err)
  refine ⟨w,bound,?_⟩
  intro j prob val raw ep ev el hp hv hl scale
  have jac := jacobian hp hv bound hl
  have last := mul_le_mul_of_nonneg_right jac (abs_nonneg scale)
  rw [← abs_mul,sub_mul] at last
  exact last

#print axioms Hcu.Attention.Fold.transfer
end Hcu.Attention.Fold
end
