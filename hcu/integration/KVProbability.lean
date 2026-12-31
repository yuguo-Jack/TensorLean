noncomputable section
namespace Hcu.Attention.KVProbability
open Raw WidePack CausalFlow
open ScheduledGradient (ops Source dot rounded bfCost Accurate)
open QueryProbability (probBudget operand coef argument ln2 altered image)
open Hcu.Masked.Packet (word32)
open KBias (row addr Seen original adjacent)
open OutputGrid (Ready Complete Logs Values scheduled)
open Spec.Numerics

-- A common memory for the two executions. The chosen row holds
-- one, all other valid rows hold minus one.
def stimulus (t h b p : ℕ) : ℝ :=
  if p = addr b h (row original 1 t) then 1 else -1

def Observed (c : Code) (g : Sync.Graph) (h t b : ℕ) (f : Flow) (a : Hist)
    (exp2 : ℝ → ℝ) (v : CausalFlow.State ℝ) :=
  ∃ neq sg cc, KBias.Machine c g v word32 neq (ops exp2) sg cc ∧
    KBias.Retires c g 0 t h b v (stimulus t h b) ∧
    neq QBias.negInf 1 = true ∧ neq QBias.negInf (-1) = true ∧ operand v f a = 0

theorem contrast {c m g f t h b a exp2 v v'}
    (good : KBias.Correction c g f original) (bad : KBias.Correction m g f adjacent)
    (jump : row original 1 t + 1 = row adjacent 1 t)
    (ht : t < 256) (hh : h < 2) (space : b+1032 ≤ 2^64)
    (pc : CausalK.Trace g .kv 0 (t/64) 2 f.affine a)
    (one : Observed c g h t b f a exp2 v) (two : Observed m g h t b f a exp2 v')
    (lo : |exp2 (argument coef 0 1)-Real.exp (ln2*argument coef 0 1)| ≤ 1/4)
    (hi : |exp2 (argument altered 0 1)-Real.exp (ln2*argument altered 0 1)| ≤ 1/4) :
    probability (ops exp2) v f a + 1/2 < probability (ops exp2) v' f a := by
  obtain ⟨neq,sg,cc,sem,ret,eq,_,z⟩ := one
  obtain ⟨neq',sg',cc',sem',ret',_,eq',z'⟩ := two
  have x := (good t h b ht hh space).2 a pc _ _ _ _ _ _ _ _ sem ret
  have y := (bad t h b ht hh space).2 a pc _ _ _ _ _ _ _ _ sem' ret'
  have diff : addr b h (row adjacent 1 t) ≠ addr b h (row original 1 t) := by
    unfold addr KVStats.address
    omega
  simp only [stimulus,diff,↓reduceIte] at x y
  unfold probability
  rw [x eq,y eq']
  change exp2 (argument coef (operand v f a) 1) + 1/2 < exp2 (argument coef (operand v' f a) (-1))
  have flip : -coef = altered := by
    norm_num [coef,altered,QBias.scaleWord,show QBias.changed QueryStats.lower = 0x3fb8aa3b by decide,
      word32,Hcu.Masked.Packet.mant32,Hcu.Masked.Packet.unit32,Hcu.Masked.Packet.exp32]
  have e : argument coef 0 (-1) = argument altered 0 1 := by
    simp [argument,QueryProbability.stage,flip]
  rw [z,z',e]
  exact QueryProbability.separate lo hi

def Fault (c : Code) (fs : List Flow) :=
  ∃ g f, Sync.graph c = some g ∧ Sync.graph (KBias.edit c) = some g ∧ f ∈ fs ∧ f.affine = 1346 ∧
    ∀ t h b, t < 256 → h < 2 → b+1032 ≤ 2^64 →
    ∀ i u xs, CausalK.Trace g .kv 0 (t/64) u i xs → g[i]? = some .halt →
      ∃ a, (f.affine::a) <:+ xs ∧ a.count f.affine = 1 ∧
        ∀ exp2 v v', Observed c g h t b f a exp2 v →
          Observed (KBias.edit c) g h t b f a exp2 v' →
          |exp2 (argument coef 0 1)-Real.exp (ln2*argument coef 0 1)| ≤ 1/4 →
          |exp2 (argument altered 0 1)-Real.exp (ln2*argument altered 0 1)| ≤ 1/4 →
          probability (ops exp2) v f a + 1/2 < probability (ops exp2) v' f a

theorem fault {c a labels qs fs} (p : KBias.Fault c a labels qs fs) : Fault c fs := by
  obtain ⟨_,_,g,f,hg,hd,hf,atPC,_,_,_,read,bad,rows,step⟩ := p
  refine ⟨g,f,hg,hd,hf,atPC,?_⟩
  intro t h b ht hh space i u xs trace halt
  obtain ⟨a,seg,count,pc⟩ := step _ _ _ _ trace halt
  exact ⟨a,seg,count,fun _ _ _ => contrast read bad (rows t ht).1 ht hh space pc⟩

#print axioms fault

def Delivered (s : Source) (g : Sync.Graph) (x t n : ℕ) (i : Fin 129) (h : Fin 2)
    (f : Flow) (ys : Hist) (v : CausalFlow.State ℝ) (p u a l err : ℝ)
    (refIn : LogStatistic.Input) :=
  if f.mul = 0 then
    v ys f.dst f.half = FloatFormat.bf16.round p ∧
    ∀ j (score ε : ℝ), LogStatistic.z refIn i h j = ↑score →
      |p-Real.exp (ln2*argument coef u a)| ≤ ε →
      |v ys f.dst f.half - Real.exp (score-l)| ≤ bfCost p + probBudget u a score l err ε
  else ∃ sub d, Seen g x (t/64) n f.sub sub ys ∧ Seen g x (t/64) n f.dpPC d sub ∧
    let dp := v (f.dpPC::d) f.dp 2
    v ys f.dst f.half = rounded (dot s i h) p dp ∧
    ∀ j (score ε : ℝ), LogStatistic.z refIn i h j = ↑score →
      |p-Real.exp (ln2*argument coef u a)| ≤ ε →
      QueryProbability.Bound s i h (v ys f.dst f.half) p dp u a score l err ε

theorem consume {s g x t n i h ys p u a l err} {f : Flow} {v : CausalFlow.State ℝ}
    (good : Accurate s) (close : |a-l| ≤ err) (refIn : LogStatistic.Input)
    (link : if f.mul = 0 then v ys f.dst f.half = FloatFormat.bf16.round p else
      ∃ sub dp, Seen g x (t/64) n f.sub sub ys ∧ Seen g x (t/64) n f.dpPC dp sub ∧
        v ys f.dst f.half = rounded (dot s i h) p (v (f.dpPC::dp) f.dp 2)) :
    Delivered s g x t n i h f ys v p u a l err refIn := by
  unfold Delivered
  split
  next direct =>
    rw [ite_eq_left direct] at link
    refine ⟨link,?_⟩
    intro j score ε _ instr
    refine (abs_sub_le _ p _).trans (add_le_add ?_ (QueryProbability.probability close instr))
    rw [link]
    exact ErrorBound.abs_roundTo_sub_le FloatFormat.bf16.p FloatFormat.bf16.emin _
  next grad =>
    rw [ite_eq_right grad] at link
    obtain ⟨sub,d,hsub,hd,eq⟩ := link
    refine ⟨sub,d,hsub,hd,eq,?_⟩
    intro j score ε _ instr
    rw [eq]
    exact QueryProbability.finish (good ..) close instr

open LogStatistic (WaveFile input radius logarithm factor maximum target)

def Relation (front : Code) (gf : Sync.Graph) (flogs : Logs) (vals : Values)
    (s : Source) (g : Sync.Graph) (x n t h : ℕ) (hh : h < 2)
    (f : Flow) (r : DeltaUse.Slot) (y : Hist) (exp2 : ℝ → ℝ)
    (v : CausalFlow.State ℝ) (a : Hist) (b : ℕ) :=
  let i := row r n t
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
        let ref := target refIn ri head
        let err := radius (input fv z) lane (LogStatistic.z refIn ri head) σ
          (logarithm fv z lane) (factor fv z lane) (maximum fv z lane) δ
        (LogStatistic.reduce (input fv z) lane = 0 → word.toNat = 0x7f800000 ∧ ref ≠ ⊤) ∧
        (0 < LogStatistic.reduce (input fv z) lane →
          ∃ l : ℝ, ref = ↑l ∧ |lse-l| ≤ err ∧ p = exp2 arg ∧
            Delivered s g x t n ri head f y v p (operand v f a) lse l err refIn)

def Schedule (front : Code) (bs : List WidePack.Group) (c : Code)
    (qs : List Chain) (fs : List Flow) (dw : Array Delta.Inst) (trees : DotTree.Trees) :=
  ∃ gf g, Sync.graph front = some gf ∧ Sync.graph c = some g ∧
    Ready front gf .out ∧ Ready c g .kv ∧
    ∀ flogs logs, Complete front gf .out flogs → Complete c g .kv logs →
    ∀ ob b, ob+66048 ≤ 2^64 → b+1032 ≤ 2^64 → ∀ vals (data : Wide.RowInput),
    let src : Source := ⟨trees,data,OutputGrid.imageO front bs flogs vals ob,ob⟩
    ∀ h x t, ∀ hh : h < 2, x < 2 → t < 256 →
    let xs := (scheduled logs h x t).hist
    ∀ chain ∈ qs, chain.transposed = true → ∀ op ∈ chain.steps,
    ∀ z ∈ uses op, ∀ half ∈ [0,1], ∃ f ∈ fs, f.pack = z.1 ∧ f.dst = z.2 ∧ f.half = half ∧
      ∃ r ∈ DeltaUse.slots false, KBias.associated c fs f r = true ∧
      ∀ y, (op.pc::y) <:+ xs → ∃ n, n < KVStats.steps x r.alt ∧
      KBias.Post c g x t h r f n xs y ∧
      ∀ exp2 (v : CausalFlow.State ℝ) neq sg cc (rest : ℕ → ℝ) db,
        db+2048 ≤ 2^64 →
        KBias.Machine c g v word32 neq (ops exp2) sg cc →
        (∀ word, LogStatistic.finite word → neq QBias.negInf (word32 word) = true) →
        KBias.Retires c g x t h b v (image flogs vals b) →
        DeltaUse.Retires c g false t h db v (ScheduledGradient.image src db rest) xs →
        ∃ a, Seen g x (t/64) n f.affine a y ∧
          (row r n t < 129 → Wide.Written dw h (row r n t)) ∧
          Relation front gf flogs vals src g x n t h hh f r y exp2 v a b

set_option maxHeartbeats 1000000 in
theorem schedule {front bs c qs fs dw trees}
    (forward : LogStatistic.Schedule front)
    (out : ScheduledDot.Schedule front bs dw trees)
    (wide : Wide.Replayed dw) (back : KBias.Schedule c qs fs) :
    Schedule front bs c qs fs dw trees := by
  obtain ⟨gf,hf,rf,_,_,writer⟩ := forward
  obtain ⟨g,hg,ready,each⟩ := back
  refine ⟨gf,g,hf,hg,rf,ready,?_⟩
  intro flogs logs frontRun run ob b fits space vals data src h x t hh hx ht xs chain hc trans op ho z hz half portOK
  have good : Accurate src := ScheduledGradient.accuracy out hf frontRun fits vals data
  obtain ⟨f,mem,pack,dstEq,halfEq,r,hr,assoc,deliver⟩ :=
    each logs run h x t hh hx ht chain hc trans op ho z hz half portOK
  refine ⟨f,mem,pack,dstEq,halfEq,r,hr,assoc,?_⟩
  intro y seg
  obtain ⟨n,hn,_,post⟩ := deliver y seg
  refine ⟨n,hn,post,?_⟩
  intro exp2 v neq sg cc rest db fit mach finite retire delta
  obtain ⟨a,ar,_,both⟩ := post ℝ (ops exp2) v word32 neq sg cc mach
  refine ⟨a,ar,fun hi => Wide.writer wide hh (by omega),?_⟩
  unfold Relation
  intro i hi blk owner lane cursor
  obtain ⟨pre,latest,source⟩ := writer flogs frontRun b h i hh hi space
  refine ⟨pre,latest,?_⟩
  intro fv scc half flags on agree idx flag branch localStep
  obtain ⟨y',word,earlier,_,store,fromLog⟩ := source vals fv scc half flags on agree idx flag branch localStep
  refine ⟨y',word,earlier,store,?_⟩
  intro δ localRun refIn σ ri head lse arg prob ref err
  obtain ⟨logVal,targetEq,zero,pos⟩ := (fromLog δ localRun).2 refIn σ
  refine ⟨zero,?_⟩
  intro live
  have eq : image flogs vals b (addr b h i) = lse := by
    change word32 ((CausalStatistic.image flogs vals b (CausalStatistic.target b h i)).getD 0).toNat = _
    rw [store]
    rfl
  have valid : neq QBias.negInf (image flogs vals b (addr b h i)) = true := by
    rw [eq]; exact finite word.toNat (pos live).1
  have hit := (both b db space fit hi).2.2.2 _ _ retire delta valid
  unfold KBias.Linked at hit
  dsimp only at hit
  have e : ScheduledGradient.image src db rest (DeltaUse.addr db h (row r n t)) =
      dot src ri head := ScheduledGradient.lookup src db rest ri head
  rw [← hit.1,e] at hit
  have actual : prob = exp2 arg := by
    change probability (ops exp2) v f a = _
    rw [((both b db space fit hi).2.2.2 _ _ retire delta valid).1]
    change exp2 (argument coef (operand v f a) (image flogs vals b (addr b h i))) = _
    rw [eq]
  exact ⟨logVal,targetEq,(pos live).2,actual,consume good (pos live).2 refIn hit.2⟩

#print axioms consume
#print axioms schedule
end Hcu.Attention.KVProbability
end
