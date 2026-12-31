noncomputable section
namespace Hcu.Attention.QueryProbability

open Hcu.Masked.Packet (word32)
open ScheduledDot (rn one ulpBudget)
open ScheduledGradient (ops)
open CausalFlow
open QueryStats (Site row)

-- LSE is a natural log. Use the literal bits from the multiply,
-- including their error relative to the change of base.
def ln2 : ℝ := Real.log 2
def coef : ℝ := word32 QBias.scaleWord
def stage (k u a : ℝ) := u + rn (k*a)
def argument (k u a : ℝ) := rn (stage k u a)

def budget (u a score logErr : ℝ) :=
  |ln2| * (ulpBudget (stage coef u a) + ulpBudget (coef*a)) +
    |ln2*u-score| + |ln2*coef+1| * |a| + logErr

theorem exponent {a l e : ℝ} (close : |a-l| ≤ e) (u score : ℝ) :
    |ln2*argument coef u a - (score-l)| ≤ budget u a score e := by
  let b := stage coef u a
  have err : |argument coef u a - (u + coef*a)| ≤ ulpBudget b + ulpBudget (coef*a) := by
    refine (abs_sub_le _ b _).trans (add_le_add (one b) ?_)
    unfold b stage
    rw [add_sub_add_left_eq_sub]
    exact one _
  have eq : ln2*argument coef u a - (score-l) =
      ln2*(argument coef u a - (u+coef*a)) + (ln2*u-score) + (ln2*coef+1)*a - (a-l) := by ring
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add ?_ close)
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul ..).le)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left err (abs_nonneg _)

theorem expStep (x y : ℝ) :
    Real.exp x - Real.exp y ≤ max (Real.exp x) (Real.exp y) * |x-y| := by
  have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x) = y by ring] at z
  calc
    _ ≤ Real.exp x * (x-y) := by linarith
    _ ≤ Real.exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)

def probBudget (u a score l e ε : ℝ) :=
  ε + max (Real.exp (ln2*argument coef u a)) (Real.exp (score-l)) * budget u a score e

theorem probability {u a score l e ε p : ℝ} (close : |a-l| ≤ e)
    (instr : |p-Real.exp (ln2*argument coef u a)| ≤ ε) :
    |p-Real.exp (score-l)| ≤ probBudget u a score l e ε := by
  let x := ln2*argument coef u a
  let y := score-l
  refine (abs_sub_le _ (Real.exp x) _).trans (add_le_add instr ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exponent close u score)
    ((Real.exp_pos x).le.trans (le_max_left _ (Real.exp y))))
  apply abs_sub_le_iff.mpr
  refine ⟨expStep x y,?_⟩
  rw [max_comm,abs_sub_comm x y]
  exact expStep y x

#print axioms probability

def altered := word32 (QBias.changed QueryStats.lower)
theorem words : -1.5 < coef ∧ coef < -1.4 ∧ 1.4 < altered ∧ altered < 1.5 := by
  norm_num [coef,altered,QBias.scaleWord,show QBias.changed QueryStats.lower = 0x3fb8aa3b by decide,
    word32,Hcu.Masked.Packet.mant32,Hcu.Masked.Packet.unit32,Hcu.Masked.Packet.exp32]

theorem small {x : ℝ} (size : |x| ≤ 2) : |rn x - x| ≤ 0.01 := by
  refine (one x).trans ?_
  unfold ulpBudget
  rw [show (Spec.Numerics.FloatFormat.fp32.p:ℤ) = 24 by decide,
    show Spec.Numerics.FloatFormat.fp32.emin = -126 by decide]
  norm_num
  linarith

theorem near {k : ℝ} (size : |k| ≤ 1.5) : |argument k 0 1 - k| ≤ 0.02 := by
  have a := small (show |k| ≤ 2 by linarith)
  have b : |rn k| ≤ 2 := by
    have h := abs_sub_le (rn k) k 0
    rw [sub_zero,sub_zero] at h
    linarith
  have e := (abs_sub_le (rn (rn k)) (rn k) k).trans (add_le_add (small b) a)
  simp only [argument,stage,zero_add,mul_one]
  linarith

-- Shared local inputs: zero score, finite LSE equal to one. The ideal
-- exponentials separate even with absolute exp2 error up to one quarter.
theorem separate {exp2 : ℝ → ℝ}
    (lo : |exp2 (argument coef 0 1)-Real.exp (ln2*argument coef 0 1)| ≤ 1/4)
    (hi : |exp2 (argument altered 0 1)-Real.exp (ln2*argument altered 0 1)| ≤ 1/4) :
    exp2 (argument coef 0 1) + 1/2 < exp2 (argument altered 0 1) := by
  obtain ⟨a,b,c,d⟩ := words
  have low := abs_le.mp (near (k:=coef) (abs_le.mpr (by constructor <;> linarith)))
  have high := abs_le.mp (near (k:=altered) (abs_le.mpr (by constructor <;> linarith)))
  have pos : 0 < ln2 := Real.log_pos (by norm_num)
  have left := Real.exp_lt_exp.mpr
    (mul_neg_of_pos_of_neg pos (by linarith : argument coef 0 1 < 0))
  have right := Real.exp_lt_exp.mpr
    (lt_mul_of_one_lt_right pos (by linarith : 1 < argument altered 0 1))
  rw [Real.exp_zero] at left
  rw [show Real.exp ln2 = 2 by exact Real.exp_log (by norm_num)] at right
  linarith [(abs_le.mp lo).2,(abs_le.mp hi).1]

#print axioms separate

open Raw WidePack CausalPath

def operand (v : CausalFlow.State ℝ) (f : Flow) (a : Hist) := v a f.score 2 * v a f.gain 2

def runAt (c : Code) (g : Sync.Graph) (h t b : ℕ) (f : Flow) (a : Hist)
    (exp2 : ℝ → ℝ) (v : CausalFlow.State ℝ) :=
  ∃ neq sg cc M, QBias.Machine c g v word32 neq (ops exp2) sg cc ∧
    QBias.Retires c g t h b v M ∧
    neq QBias.negInf 1 = true ∧ M (CausalStatistic.target b h (CausalTail.row t)) = 1 ∧
    operand v f a = 0

theorem readAt {c fs f coeff g w h t b a exp2 v}
    (all : QBias.Delivered coeff c fs) (hg : Sync.graph c = some g) (hf : f ∈ fs)
    (same : DeltaUse.same c true QBias.first f = true) (hh : h < 2) (ht : t < 256)
    (hw : w = t/64) (space : b+1032 ≤ 2^64) (pc : Walk g .dq 0 w f.affine a)
    (run : runAt c g h t b f a exp2 v) :
    CausalFlow.probability (ops exp2) v f a =
      exp2 (argument (word32 (coeff QueryStats.lower)) 0 1) := by
  obtain ⟨g',hg',each⟩ := all
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  obtain ⟨neq,sg,cc,M,mach,ret,valid,input,e⟩ := run
  subst w
  have live : QueryStats.row (DeltaUse.site QBias.first) t < 129 := by
    change 0 + CausalTail.row t < 129
    have := (QueryStats.lanes (s:=QueryStats.lower) ht).2.1
    omega
  have data := (each f hf QBias.first (by decide +kernel) same t h b ht hh space live).2
    a pc ℝ (ops exp2) v word32 neq sg cc M mach ret
  have eq : M (QueryStats.pos b h (row (DeltaUse.site QBias.first) t) false) = 1 := by
    change M (CausalStatistic.target b h (0 + CausalTail.row t)) = 1
    rw [zero_add,input]
  dsimp only at data
  rw [eq] at data
  rw [(data valid).2]
  change exp2 (argument (word32 (coeff QueryStats.lower)) (operand v f a) 1) = _
  rw [e]

def Fault (c : Code) (qs : List Chain) (fs : List Flow) :=
  ∃ g f, Sync.graph c = some g ∧ Sync.graph (QBias.edit c) = some g ∧ f ∈ fs ∧
    CausalFlow.Certified (QBias.edit c) qs fs ∧ f.affine = 1035 ∧
    ∀ h t b, h < 2 → t < 256 → b + 1032 ≤ 2^64 →
    ∀ i xs, Walk g .dq 0 (t/64) i xs → g[i]? = some .halt →
      ∃ a, Walk g .dq 0 (t/64) f.affine a ∧ a <:+ xs ∧
        ∀ exp2 v v', runAt c g h t b f a exp2 v →
          runAt (QBias.edit c) g h t b f a exp2 v' →
          |exp2 (argument coef 0 1)-Real.exp (ln2*argument coef 0 1)| ≤ 1/4 →
          |exp2 (argument altered 0 1)-Real.exp (ln2*argument altered 0 1)| ≤ 1/4 →
          CausalFlow.probability (ops exp2) v f a + 1/2 <
            CausalFlow.probability (ops exp2) v' f a

theorem fault {c qs fs l ages} (ok : QBias.Delivered QBias.standard c fs)
    (bad : QBias.Fault c qs fs l ages) : Fault c qs fs := by
  obtain ⟨_,variant,other,g,f,hg,hd,hf,addr,changed,orig,cross⟩ := bad
  refine ⟨g,f,hg,hd,hf,other,addr,?_⟩
  intro h t b hh ht space i xs trace halt
  obtain ⟨a,pc,seg⟩ := cross _ _ _ trace halt
  refine ⟨a,pc,seg,?_⟩
  intro exp2 v v' original modified left right
  rw [readAt ok hg hf orig hh ht rfl space pc original,readAt variant hd hf changed hh ht rfl space pc modified]
  exact separate left right

#print axioms fault

open ScheduledGradient (Source dot rounded cost)
open ScheduledDot (BadRow values shift costs)
open OutputGrid (Complete Ready scheduled Logs Values)

def Bound (s : Source) (i : Fin 129) (h : Fin 2)
    (y p v' u a score l e ε : ℝ) :=
  let out := values s.oBase s.output i h
  let rad := Fold.roundCost (costs (s.trees (Wide.stripe i)) (ScheduledDot.products s.input i h out))
  let δ := dot s i h
  let ref := Real.exp (score-l)
  let ep := probBudget u a score l e ε
  |p-ref| ≤ ep ∧
  (BadRow s.oBase s.output i h ∨ ∀ v ev, |v'-v| ≤ ev →
    |y - ref*(v-Wide.reference s.input i h)| ≤ Fold.jacCost ref (v'-δ) ep ev
      (|shift s.input i h out|+rad) (cost δ p v'))

theorem finish {s i h y p v' u a score l e ε}
    (raw : ScheduledGradient.Error s i h y p v') (close : |a-l| ≤ e)
    (instr : |p-Real.exp (ln2*argument coef u a)| ≤ ε) :
    Bound s i h y p v' u a score l e ε := by
  have prob := probability (score:=score) close instr
  refine ⟨prob,?_⟩
  rcases raw with bad|⟨_,jac⟩
  · exact Or.inl bad
  exact Or.inr fun v ev hv => jac _ _ _ _ prob hv

theorem before {g k x w i xs j ys} (path : Walk g k x w i xs)
    (sub : (j::ys) <:+ xs) : Walk g k x w j ys := by
  obtain ⟨gap,eq⟩ := sub
  induction path generalizing gap with
  | start => simp at eq
  | next p _ _ _ ih =>
    cases gap with
    | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact p
    | cons _ gap =>
      simp only [List.cons_append,List.cons.injEq] at eq
      exact ih _ eq.2

theorem affine {f : Flow} {g w i xs y p m a} (tr : Walk g .dq 0 w i xs)
    (part : y <:+ xs) (pack : Prior g y f.pack p) (mul : Prior g p f.mul m)
    (orig : Origin g f m a) : Walk g .dq 0 w f.affine a := by
  obtain ⟨z,hz,_,gap,eq⟩ := orig
  have sub : (f.affine::a) <:+ z := ⟨gap,eq.symm⟩
  exact before tr (sub.trans
    ((DeltaUse.before hz).trans ((DeltaUse.before mul).trans ((DeltaUse.before pack).trans part))))

def image (logs : Logs) (obs : Values) (b p : ℕ) : ℝ :=
  word32 ((CausalStatistic.image logs obs b p).getD 0).toNat

open LogStatistic (WaveFile input radius logarithm factor maximum target)

-- The LSE writer and O writer share the same completed forward
-- schedule and observations. No independent "correct LSE" is supplied.
def Relation (front : Code) (gf : Sync.Graph) (flogs : Logs) (vals : Values)
    (s : Source) (t h : ℕ) (hh : h < 2)
    (f : Flow) (r : DeltaUse.Slot) (y : Hist) (exp2 : ℝ → ℝ)
    (v : CausalFlow.State ℝ) (a d : Hist) (b : ℕ) :=
  let i := row (DeltaUse.site r) t
  ∀ hi : i < 129,
    let blk := CausalStatistic.block i
    let owner := CausalStatistic.owner i
    let lane := owner%64
    let cursor := scheduled flogs h blk owner
    ∃ pre, FinalCell.latest (· = 1635) cursor.hist = some (1635,pre) ∧
    ∀ (fv : WaveFile) scc half flags on,
      LogStatistic.agree fv vals h blk (owner/64) →
      (∀ j, j < 64 → NormalPath.Index front gf (fv j) j) →
      StoreValue.Flags front gf (cursor.pc::cursor.hist) →
      NormalPath.Branch front gf (1635::pre) (fv lane) scc →
      MaskOperands.Sem .out front gf half flags on (fv lane) →
      ∃ z word, (1536::z) <:+ pre ∧
        CausalStatistic.image flogs vals b (CausalStatistic.target b h i) = some word ∧
        ∀ δ, LogStatistic.Local fv z lane δ →
        ∀ refIn σ, let ri : Fin 129 := ⟨i,hi⟩
        let head : Fin 2 := ⟨h,hh⟩
        let lse := word32 word.toNat
        let arg := argument coef (operand v f a) lse
        let p := CausalFlow.probability (ops exp2) v f a
        let dp := v (f.dpPC::d) f.dp 2
        let ref := target refIn ri head
        let err := radius (input fv z) lane (LogStatistic.z refIn ri head) σ
          (logarithm fv z lane) (factor fv z lane) (maximum fv z lane) δ
        (LogStatistic.reduce (input fv z) lane = 0 → word.toNat = 0x7f800000 ∧ ref ≠ ⊤) ∧
        (0 < LogStatistic.reduce (input fv z) lane →
          ∃ l : ℝ, ref = ↑l ∧ |lse-l| ≤ err ∧ p = exp2 arg ∧
            v y f.dst f.half = rounded (dot s ri head) p dp ∧
            ∀ j (score ε : ℝ), LogStatistic.z refIn ri head j = ↑score →
              |exp2 arg-Real.exp (ln2*arg)| ≤ ε →
              Bound s ri head (v y f.dst f.half) p dp (operand v f a) lse score l err ε)

def Schedule (front : Code) (bs : List WidePack.Group) (c : Code)
    (qs : List Chain) (fs : List Flow) (dw : Array Delta.Inst) (trees : DotTree.Trees) :=
  ∃ gf g, Sync.graph front = some gf ∧ Sync.graph c = some g ∧
    Ready front gf .out ∧ Ready c g .dq ∧
    ∀ flogs logs, Complete front gf .out flogs → Complete c g .dq logs →
    ∀ ob b, ob+66048 ≤ 2^64 → b+1032 ≤ 2^64 → ∀ vals (data : Wide.RowInput),
    let src : Source := ⟨trees,data,OutputGrid.imageO front bs flogs vals ob,ob⟩
    ∀ h t, ∀ hh : h < 2, t < 256 →
    let xs := (scheduled logs h 0 t).hist
    ∀ chain ∈ qs, chain.transposed = true → ∀ op ∈ chain.steps,
    ∀ z ∈ uses op, ∀ half ∈ [0,1], ∃ f ∈ fs, f.pack = z.1 ∧ f.dst = z.2 ∧ f.half = half ∧
      ∀ y, (op.pc::y) <:+ xs →
      ∀ exp2 (v : CausalFlow.State ℝ) neq sg cc (rest : ℕ → ℝ) db,
        db+2048 ≤ 2^64 →
        QBias.Machine c g v word32 neq (ops exp2) sg cc →
        (∀ word, LogStatistic.finite word → neq QBias.negInf (word32 word) = true) →
        QBias.Retires c g t h b v (image flogs vals b) →
        DeltaUse.Retires c g true t h db v (ScheduledGradient.image src db rest) xs →
        ∃ r ∈ DeltaUse.slots true, DeltaUse.same c true r f = true ∧
          ScheduledGradient.Used src c g true r t h 0 db hh dw exp2 v f y ∧
          ∃ p m a u d, Prior g y f.pack p ∧ Prior g p f.mul m ∧ Origin g f m a ∧
            Prior g m f.sub u ∧ Prior g u f.dpPC d ∧ Walk g .dq 0 (t/64) f.affine a ∧
            Relation front gf flogs vals src t h hh f r y exp2 v a d b

set_option maxHeartbeats 1000000 in
theorem schedule {front bs c qs fs dw trees}
    (forward : LogStatistic.Schedule front)
    (grad : ScheduledGradient.Schedule front bs c true qs fs dw trees)
    (query : QBias.Delivered QBias.standard c fs) :
    Schedule front bs c qs fs dw trees := by
  obtain ⟨gf,g,hf,hg,rf,ready,each⟩ := grad
  obtain ⟨gf',hf',_,_,_,writer⟩ := forward
  obtain ⟨g',hg',reader⟩ := query
  obtain rfl := Option.some.inj (hf.symm.trans hf')
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨gf,g,hf,hg,rf,ready,?_⟩
  intro flogs logs frontRun run ob b fits space vals data src h t hh ht xs chain hc trans op ho z hz half portOK
  obtain ⟨f,mem,pack,dstEq,halfEq,deliver⟩ :=
    each flogs logs frontRun run ob fits vals data h 0 t hh (by decide) ht chain hc trans op ho z hz half portOK
  refine ⟨f,mem,pack,dstEq,halfEq,?_⟩
  intro y seg exp2 v neq sg cc rest db fit mach finite retire delta
  rcases deliver y seg exp2 v rest db fit mach.alu delta with direct|⟨r,hr,same,use⟩
  · exact absurd direct.1 (by decide)
  refine ⟨r,hr,same,use,?_⟩
  obtain ⟨p,m,a,u,d,l,hp,hm,orig,hu,hd,_,_,_,_,_,_,_,bound⟩ := use
  obtain ⟨trace,_⟩ := ready.2 logs run h 0 t hh (by decide) ht
  have sub : y <:+ xs := (List.suffix_cons op.pc y).trans seg
  have path := affine (f:=f) (CausalK.base trace) sub hp hm orig
  refine ⟨p,m,a,u,d,hp,hm,orig,hu,hd,path,?_⟩
  unfold Relation
  intro i hi blk owner lane cursor
  obtain ⟨pre,latest,source⟩ := writer flogs frontRun b h i hh hi space
  refine ⟨pre,latest,?_⟩
  intro fv scc half flags on agree idx flag branch localStep
  obtain ⟨y',word,earlier,_,store,fromLog⟩ := source vals fv scc half flags on agree idx flag branch localStep
  refine ⟨y',word,earlier,store,?_⟩
  intro δ localRun refIn σ ri head lse arg prob dp ref err
  obtain ⟨logVal,targetEq,zero,pos⟩ := (fromLog δ localRun).2 refIn σ
  refine ⟨zero,?_⟩
  intro live
  have eq : image flogs vals b (QueryStats.pos b h i false) = lse := by
    change word32 ((CausalStatistic.image flogs vals b (CausalStatistic.target b h i)).getD 0).toNat = _
    rw [store]
    rfl
  have valid : neq QBias.negInf (image flogs vals b (QueryStats.pos b h i false)) = true := by
    rw [eq]; exact finite word.toNat (pos live).1
  have lp := (reader f mem r hr same t h b ht hh space hi).2
    a path ℝ (ops exp2) v word32 neq sg cc _ mach retire valid
  have actual : prob = exp2 arg := by
    change CausalFlow.probability (ops exp2) v f a = _
    rw [lp.2]
    change exp2 (argument coef (operand v f a) (image flogs vals b (QueryStats.pos b h i false))) = _
    rw [eq]
  obtain ⟨val,cost⟩ := bound hi
  refine ⟨logVal,targetEq,(pos live).2,actual,val,?_⟩
  intro j score ε _ good
  rw [← actual] at good
  exact finish cost (pos live).2 good

#print axioms schedule
end Hcu.Attention.QueryProbability
end
