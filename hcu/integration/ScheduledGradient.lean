noncomputable section
namespace Hcu.Attention.ScheduledGradient
open Spec.Numerics CausalFlow DeltaUse DotTree
open ScheduledDot (rn one ulpBudget products values shift costs reduce BadRow Verdict)
open OutputGrid (Image Logs Complete Ready)

-- Only the exponential approximation is a free operation here.
def ops (exp : ℝ → ℝ) : Ops ℝ :=
  ⟨fun a b d => rn (a*b+d),exp,fun a b => rn (a-b),fun a b => rn (a*b),FloatFormat.bf16.round⟩

def rounded (delta p dp : ℝ) :=
  FloatFormat.bf16.round (rn (rn (dp-delta) * p))

def bfCost (z : ℝ) := (2:ℝ)^(-(FloatFormat.bf16.p : ℤ)) * |z| +
    2^(FloatFormat.bf16.emin - (FloatFormat.bf16.p : ℤ))

def cost (delta p dp : ℝ) :=
  let d := dp-delta
  let m := rn d * p
  bfCost (rn m) + (ulpBudget m + ulpBudget d * |p|)

theorem arithmetic (delta p dp : ℝ) :
    |rounded delta p dp - p*(dp-delta)| ≤ cost delta p dp := by
  let m := rn (dp-delta)*p
  have cast : |FloatFormat.bf16.round (rn m)-rn m| ≤ bfCost (rn m) :=
    ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin (rn m)
  refine (abs_sub_le _ (rn m) _).trans (add_le_add cast ?_)
  refine (abs_sub_le _ m _).trans (add_le_add (one m) ?_)
  rw [show m-p*(dp-delta) = (rn (dp-delta)-(dp-delta))*p by unfold m; ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (one _) (abs_nonneg _)

structure Source where
  trees : Trees
  input : Wide.RowInput
  output : Image
  oBase : ℕ

def dot (s : Source) (r : Fin 129) (h : Fin 2) : ℝ :=
  (reduce (s.trees (Wide.stripe r))
    (ScheduledDot.products s.input r h (values s.oBase s.output r h))).x1 0

-- Construct the valid part of the delta image, using the actual
-- scheduled output and the decoded reduction tree. Padding is free.
def image (s : Source) (base : ℕ) (rest : ℕ → ℝ) (p : ℕ) : ℝ :=
  let i := (p-base)/4%256
  let h := (p-base)/1024
  if base ≤ p ∧ (p-base)%4 = 0 then
   if hr : i < 129 then
     if hh : h < 2 then dot s ⟨i,hr⟩ ⟨h,hh⟩ else rest p
   else rest p
  else rest p

theorem lookup (s : Source) (base : ℕ) (rest : ℕ → ℝ) (i : Fin 129) (h : Fin 2) :
    image s base rest (addr base h i) = dot s i h := by
  have a : (addr base h i-base)/4%256 = i.val := by unfold addr; omega
  have b : (addr base h i-base)/1024 = h.val := by unfold addr; omega
  unfold image
  have aligned : base ≤ addr base h i ∧ (addr base h i-base)%4 = 0 := by unfold addr; omega
  simp [a,b,i.isLt,h.isLt,aligned]

def Error (s : Source) (r : Fin 129) (h : Fin 2) (y p' v' : ℝ) :=
  let a := s.input
  let o := values s.oBase s.output r h
  let rad := Fold.roundCost (costs (s.trees (Wide.stripe r)) (ScheduledDot.products a r h o))
  let delta := dot s r h
  BadRow s.oBase s.output r h ∨
    Verdict delta (Wide.reference a r h) (shift a r h o) rad ∧
    ∀ p v ep ev, |p'-p| ≤ ep → |v'-v| ≤ ev →
      |y - p*(v-Wide.reference a r h)| ≤ Fold.jacCost p (v'-delta) ep ev
        (|shift a r h o|+rad) (cost delta p' v')

#print axioms arithmetic
#print axioms lookup

def Accurate (s : Source) := ∀ r h (p dp : ℝ), Error s r h (rounded (dot s r h) p dp) p dp

theorem accuracy {front bs dw trees} (sc : ScheduledDot.Schedule front bs dw trees)
    {g} (hg : Sync.graph front = some g) {logs} (done : Complete front g .out logs)
    {ob} (space : ob+66048 ≤ 2^64) (vals : OutputGrid.Values) (a : Wide.RowInput) :
    Accurate ⟨trees,a,OutputGrid.imageO front bs logs vals ob,ob⟩ := by
  obtain ⟨g',hg',_,each⟩ := sc
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  intro r h p' v'
  rcases (each logs done ob space vals a r h).2 with bad|⟨_,_,verdict,jac⟩
  · exact Or.inl bad
  exact Or.inr ⟨verdict,fun p v ep ev hp hv =>
    jac p p' v v' _ ep ev _ hp hv (arithmetic ..)⟩

open Raw WidePack
-- Keep the dynamic origins of the score, dP and the issued delta together.
-- Padding participates in the instruction trace but is not an NV row.
def Used (s : Source) (c : Code) (g : Sync.Graph) (q : Bool) (r : Slot)
    (t h x b : ℕ) (hh : h < 2) (dw : Array Delta.Inst) (exp : ℝ → ℝ)
    (v : CausalFlow.State ℝ) (f : Flow) (y : Hist) :=
  ∃ p m a u d l, Prior g y f.pack p ∧ Prior g p f.mul m ∧ Origin g f m a ∧
    Prior g m f.sub u ∧ Prior g u f.dpPC d ∧ Prior g u (DeltaUse.issue q r) l ∧
    (∃ gap, u = gap ++ DeltaUse.issue q r::l ∧ VMHistory.Drained c gap) ∧
    let n := l.count (DeltaUse.issue q r)
    let i := index q r t n
    n < count q r x ∧ i < 256 ∧ Wide.Written dw h i ∧
    Access c g q r t h n b (addr b h i) ∧ addr b h i + 4 ≤ b+2048 ∧
    ∀ hi : i < 129, let row : Fin 129 := ⟨i,hi⟩
    let head : Fin 2 := ⟨h,hh⟩
    let prob := probability (ops exp) v f a
    let grad := v (f.dpPC::d) f.dp 2
    v y f.dst f.half = rounded (dot s row head) prob grad ∧
    Error s row head (v y f.dst f.half) prob grad

theorem used {s c g q r t h x b dw exp v rest f y}
    (good : Accurate s) (hh : h < 2)
    (use : Folded c g q r t h x b dw (ops exp) v (image s b rest) f y) :
    Used s c g q r t h x b hh dw exp v f y := by
  obtain ⟨p,m,a,u,d,l,hp,hm,orig,hu,hd,hl,drain,nOK,small,written,access,bound,val⟩ := use
  refine ⟨p,m,a,u,d,l,hp,hm,orig,hu,hd,hl,drain,nOK,small,written,access,bound,?_⟩
  intro hi row head prob grad
  have read : image s b rest (addr b h (index q r t (l.count (DeltaUse.issue q r)))) =
      dot s row head := lookup s b rest row head
  rw [val,read]
  exact ⟨rfl,good row head prob grad⟩

open OutputGrid (scheduled)

def Schedule (front : Code) (bs : List WidePack.Group) (c : Code) (q : Bool)
    (qs : List Chain) (fs : List Flow) (dw : Array Delta.Inst) (trees : Trees) :=
  ∃ gf g, Sync.graph front = some gf ∧ Sync.graph c = some g ∧
    Ready front gf .out ∧ Ready c g (k q) ∧
    ∀ flogs logs, Complete front gf .out flogs → Complete c g (k q) logs →
    ∀ ob, ob+66048 ≤ 2^64 → ∀ vals (input : Wide.RowInput),
    let src : Source := ⟨trees,input,OutputGrid.imageO front bs flogs vals ob,ob⟩
    ∀ h x t, ∀ hh : h < 2, x < CausalPath.bound (k q) → t < 256 →
    let xs := (scheduled logs h x t).hist
    ∀ chain ∈ qs, chain.transposed = true → ∀ s ∈ chain.steps,
    ∀ z ∈ uses s, ∀ half ∈ [0,1], ∃ f ∈ fs, f.pack = z.1 ∧ f.dst = z.2 ∧ f.half = half ∧
      ∀ y, (s.pc::y) <:+ xs → ∀ exp (v : CausalFlow.State ℝ) (rest : ℕ → ℝ) b,
        b+2048 ≤ 2^64 → Sem c g (ops exp) v → Retires c g q t h b v (image src b rest) xs →
        (q = false ∧ f.mul = 0 ∧ Result (ops exp) v g f y) ∨
        (∃ r ∈ slots q, same c q r f = true ∧ Used src c g q r t h x b hh dw exp v f y)

theorem schedule {front bs c q qs fs dw trees}
    (a : ScheduledDot.Schedule front bs dw trees) (b : DeltaUse.AllUses c q qs fs dw) :
    Schedule front bs c q qs fs dw trees := by
  obtain ⟨gf,hgf,rf,_⟩ := id a
  obtain ⟨g,hg,ready,each⟩ := b
  refine ⟨gf,g,hgf,hg,rf,ready,?_⟩
  intro flogs logs frontRun run ob fits vals input src h x t hh hx ht xs chain hc trans s hs z hz half portOK
  have good : Accurate src := accuracy a hgf frontRun fits vals input
  obtain ⟨f,hf,pack,dstEq,halfEq,deliver⟩ := each logs run h x t hh hx ht chain hc trans s hs z hz half portOK
  refine ⟨f,hf,pack,dstEq,halfEq,?_⟩
  intro y seg exp v rest base space sem retire
  rcases deliver y seg ℝ (ops exp) v (image src base rest) base space sem retire with direct|⟨r,mem,matchDP,use⟩
  · exact Or.inl direct
  exact Or.inr ⟨r,mem,matchDP,used good hh use⟩

#print axioms accuracy
#print axioms used
#print axioms schedule


open Hcu.Butterfly
open ScheduledDot (op)

theorem integral (n : ℕ) (h : n < 2^24) : rn (n:ℝ) = n := Hcu.Masked.Packet.roundNat h

theorem laneSum (t : Expr) (n : ℕ) (small : n ≤ 1) (ht : (terms t).length ≤ 16) :
    DotTree.eval (fun _ => (n:ℝ)) op t = ((terms t).length * n : ℕ) := by
  induction t with
  | mul pc a b =>
    simpa [terms,DotTree.eval,op] using integral n (by omega)
  | fma pc a b x ih =>
    simp only [terms,List.length_cons] at ht ⊢
    rw [DotTree.eval,ih (by omega),← Nat.cast_add,Nat.succ_mul,add_comm n]
    exact integral _ (by have z := Nat.mul_le_mul_right n (show (terms x).length ≤ 16 by omega); omega)
  | add pc x y ix iy =>
    simp only [terms,List.length_append] at ht ⊢
    rw [DotTree.eval,ix (by omega),iy (by omega),← Nat.cast_add,Nat.add_mul]
    exact integral _ (by
      have u := Nat.mul_le_mul_right n (show (terms x).length ≤ 16 by omega)
      have z := Nat.mul_le_mul_right n (show (terms y).length ≤ 16 by omega)
      omega)

theorem bf128 : FloatFormat.bf16.round (128:ℝ) = 128 := by
  have lg : Int.log 2 (128:ℝ) = 7 := by
    have aux := Int.log_zpow (R := ℝ) (b := 2) (by decide) (7 : ℤ)
    rw [show (128:ℝ) = (↑(2:ℕ):ℝ)^(7:ℤ) by norm_num]
    exact aux
  have u : ulp FloatFormat.bf16.p FloatFormat.bf16.emin (128:ℝ) = 1 := by
    unfold ulp
    rw [abs_of_pos (by norm_num),lg]
    rw [show max 7 FloatFormat.bf16.emin - ((FloatFormat.bf16.p:ℤ)-1) = 0 by decide, zpow_zero]
  rw [FloatFormat.round,roundTo,u]
  norm_num [roundEven]

theorem summed (t : Expr) (ht : (terms t).length = 16) (n : ℕ) (hn : n ≤ 1) :
    (reduce t (fun _ _ => (n:ℝ))).x1 0 = (128:ℝ)*n := by
  have init (_l : Fin 8) : DotTree.eval (fun _ => (n:ℝ)) op t = ((16*n : ℕ) : ℝ) := by
    rw [laneSum t n hn ht.le,ht]
  have twice (m : ℕ) (x : Fold.Eight) (k : ℕ) (small : k ≤ 64)
      (same : ∀ i, x i = (k:ℝ)) (j) : ScheduledDot.next m x j = ((k+k:ℕ):ℝ) := by
    unfold ScheduledDot.next exchange
    rw [same,same,← Nat.cast_add,integral _ (by omega)]
  have eq := twice 1 _ _ (by omega) (twice 2 _ _ (by omega)
    (twice 4 _ _ (by omega) init)) 0
  unfold reduce
  refine eq.trans ?_
  push_cast
  ring

-- One common all-ones O image. Only dO at the selected row is live.
-- This is a local stimulus at the dot and dS inputs, not a claim that
-- one complete attention launch necessarily generates these operands.
def stimulus (trees : Trees) (r : Fin 129) : Source :=
  ⟨trees,⟨fun _ _ _ _ => 1, fun _ i _ _ => if i = r then 1 else 0, false⟩,
   fun _ => some 0x3f80,0⟩

theorem distinct {dw ps trees roots} (ok : Wide.Checked dw ps)
    (fit : matchesPairs ps trees roots = true) (r i : Fin 129) (h : Fin 2) :
    dot (stimulus trees r) i h = if i = r then 128 else 0 := by
  have hj : Wide.stripe i < 4 := by unfold Wide.stripe; omega
  simp only [matchesPairs,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at fit
  have size : (terms (trees (Wide.stripe i))).length = 16 := by
    rw [(fit _ hj).2, (ok.2.1 _ hj).2.2.length_eq]
    simp [Hcu.Butterfly.expected]
  let n : ℕ := if i = r then 1 else 0
  have eq := summed _ size n (by unfold n; split <;> decide)
  unfold dot ScheduledDot.products values
  simp only [stimulus,Option.getD_some,ScheduledDot.units.1,mul_one]
  by_cases same : i = r <;> simpa [n,same] using eq

theorem contrast : rounded 128 1 128 = 0 ∧ rounded 0 1 128 = 128 := by
  have a : rn 128 = 128 := by simpa using integral 128 (by decide)
  have b : rn 0 = 0 := by simpa using integral 0 (by decide)
  have z : FloatFormat.bf16.round (0:ℝ) = 0 := by rw [FloatFormat.round,ErrorBound.roundTo_zero]
  simp [rounded,a,b,z,bf128]

def first : Slot := ⟨false,0,0⟩
def switched (q : Bool) : Slot := ⟨false,if q then 4 else 1,0⟩
def redirect (c : Code) (q : Bool) (fs : List Flow) :=
  fs.any fun f =>
    f.sub == DeltaUse.source q && same c q first f &&
    (changed q f).deltaPC == DeltaUse.issue q (switched q) &&
    (changed q f).delta == dst q (switched q)

def Fault (c : Code) (q : Bool) (qs : List Chain) (fs : List Flow)
    (dw : Array Delta.Inst) (trees : Trees) :=
  DeltaUse.Fault c q qs fs ∧
  (∃ f ∈ fs, f.sub = DeltaUse.source q ∧ same c q first f = true ∧
    (changed q f).deltaPC = DeltaUse.issue q (switched q) ∧
    (changed q f).delta = dst q (switched q)) ∧
  ∃ g, Sync.graph c = some g ∧
    ∀ t, t < 256 → ∀ (h : Fin 2) b, b+2048 ≤ 2^64 →
    let n := if q then 0 else 1
    ∃ i j : Fin 129, i.val = index q first t n ∧ j.val = index q (switched q) t n ∧
      Access c g q first t h n b (addr b h i) ∧
      Access c g q (switched q) t h n b (addr b h j) ∧
      Wide.Written dw h i ∧ Wide.Written dw h j ∧
      ∀ rest, let M := image (stimulus trees i) b rest
      rounded (M (addr b h i)) 1 128 = 0 ∧ rounded (M (addr b h j)) 1 128 = 128

theorem fault {c q qs fs dw trees ps roots} (bad : DeltaUse.Fault c q qs fs)
    (changeOK : redirect c q fs = true) (ck : Checked c q)
    (all : AllUses c q qs fs dw) (ok : Wide.Checked dw ps)
    (fit : matchesPairs ps trees roots = true) : Fault c q qs fs dw trees := by
  obtain ⟨g,hg,_⟩ := all
  refine ⟨bad,?_,g,hg,?_⟩
  · simp only [redirect,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at changeOK
    obtain ⟨f,mem,⟨⟨sub,a⟩,u⟩,v⟩ := changeOK
    exact ⟨f,mem,sub,a,u,v⟩
  intro t ht h b space n
  have loc := bad.2.2.2.2 t ht
  let r := index q first t n
  let w := index q (switched q) t n
  change r + (if q then 64 else 1) = w ∧ w < 129 at loc
  let i : Fin 129 := ⟨r,by omega⟩
  let j : Fin 129 := ⟨w,loc.2⟩
  have ne : j ≠ i := by
    intro e
    have k : w = r := congrArg Fin.val e
    have nz : 0 < (if q then 64 else 1 : ℕ) := by split <;> decide
    have plus := loc.1.trans k
    exact (Nat.ne_of_gt (Nat.lt_add_of_pos_right nz)) plus
  have accesses (z : Slot) (hz : z = first ∨ z = switched q) :=
    (DeltaUse.read ck hg (r:=z) (x:=0) (n:=n)
      (by rcases hz with rfl|rfl <;> cases q <;> decide +kernel)
      h.isLt ht (by cases q <;> decide)
      (by rcases hz with rfl|rfl <;> unfold n <;> cases q <;> decide) space).1
  have written (p : Fin 129) := (ScheduledDot.compare ok fit (stimulus trees i).input p h (fun _ => 1)).1
  refine ⟨i,j,rfl,rfl,accesses _ (Or.inl rfl),accesses _ (Or.inr rfl),written i,written j,?_⟩
  intro rest M
  unfold M
  rw [lookup,lookup,distinct ok fit,distinct ok fit,ite_eq_left rfl,ite_eq_right ne]
  exact contrast

#print axioms distinct
#print axioms contrast
#print axioms fault

end Hcu.Attention.ScheduledGradient
end
