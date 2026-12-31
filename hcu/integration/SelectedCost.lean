noncomputable section
namespace Hcu.Attention.SelectedCost
open Raw WidePack CausalFlow DynamicChain
open LogStatistic (Input z)
open LogitPath (anchor port file Follows Outcome Flags Result)
open LogitCost (finite model refPairs arithmetic cost upper)
open Hcu.Masked.Packet (word32)
open DirectCost (price)
open GainScore (scale gain inner)
open ScheduledGradient (ops)
open QueryProbability (operand ln2 probBudget)
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

-- Both projections use the thread of the selected lane and the
-- current key/query tile. No free i,j in the delivered bound.
def row (q : Bool) (s : DeltaUse.Slot) (n t : ℕ) :=
  if q then QueryMask.query s t else KVMask.query s n t
def col (q : Bool) (s : DeltaUse.Slot) (b n t : ℕ) :=
  if q then QueryMask.key s n t else KVMask.key s b t
def count (q : Bool) (s : DeltaUse.Slot) (b : ℕ) :=
  if q then QueryMask.trips s.alt else KVStats.steps b s.alt

def Local (c : Code) (l : Reconverge.Labels) (q : Bool) (s : DeltaUse.Slot)
    (b n t : ℕ) (f : Flow) (ys : Hist) (flag : Flags) :=
  if q then
    ∃ w, QueryMask.inputs c s.alt n t = some w ∧
      QueryLink.Local c l s.alt w flag (anchor true s) f.affine ys
  else
    ∃ skip v, KVLink.observe c s.alt b n t = some (skip,v) ∧
      KVLink.Local c l s.alt skip v flag (anchor false s) f.affine ys

def decodes (c : Code) (l : Reconverge.Labels) (q : Bool) (fs : List Flow) :=
  if q then QueryLink.check c l fs = true ∧ QueryMask.check c = true
  else KVLink.check c l fs = true ∧ KVMask.checked c = true

theorem agrees {c l q fs g f s b n t ys flag out} (valid : decodes c l q fs)
    (graph : Sync.graph c = some g) (hs : s ∈ DeltaUse.slots q) (hf : f ∈ fs)
    (same : LogitPath.same c q fs f s = true)
    (hb : b < CausalGrid.width q) (hn : n < count q s b) (ht : t < 256)
    (hj : col q s b n t < 129) (path : Arrive g f.affine ys)
    (link : Follows c l flag (anchor q s) (port c q s) ys (256+f.score) out)
    (localOps : Local c l q s b n t f ys flag) :
    finite out = decide (col q s b n t ≤ row q s n t) := by
  have sameTag : finite out = QueryLink.live out := by cases out <;> rfl
  rw [sameTag]
  cases q
  · change KVLink.check c l fs = true ∧ KVMask.checked c = true at valid
    obtain ⟨skip,v,eq,choose⟩ :=
      KVLink.select valid.1 valid.2 graph hs hf same hb hn ht path link
    simp only [Local,Bool.false_eq_true,↓reduceIte,eq,Option.some.injEq,Prod.mk.injEq] at localOps
    obtain ⟨_,_,⟨rfl,rfl⟩,facts⟩ := localOps
    exact choose facts
  · change QueryLink.check c l fs = true ∧ QueryMask.check c = true at valid
    obtain ⟨w,eq,choose⟩ :=
      QueryLink.select valid.1 valid.2 graph hs hf same hn ht path link
    simp only [Local,↓reduceIte,eq,Option.some.injEq] at localOps
    obtain ⟨_,rfl,facts⟩ := localOps
    rw [choose facts]
    change QueryMask.key s n t < 129 at hj
    simp only [QueryLink.active,hj,true_and,row,col,↓reduceIte]

def Bound (c : Code) (l : Reconverge.Labels) (g : Sync.Graph) (f : Flow)
    (ys : Hist) (flag : Flags) (lane : ℕ) (x : Input) (i j : Fin 129) (h : Fin 2) :=
  ∃ (es : List Visit) (d : ℕ), es.length = 8 ∧ d < 4 ∧ (∀ e ∈ es, Arrive g e.1.pc e.2) ∧
    ∀ (v : Wave ℝ) (sg : Hist → ℕ → ℕ) arg exp2 mac neg,
      let scalar := fun y r => word32 (sg y r)
      GainScore.Field arg →
      Gain.Machine c g (v lane) sg word32 arg →
      LogitPath.Machine c g l flag (file v scalar lane) neg →
      Accumulator.Local c true g l v scalar (ops exp2) mac 0 →
      let s := v lane ys f.score 2
      let u := operand (v lane) f ys
      u = s*gain ∧ (stream v lane d es).length = 128 ∧
      ∀ ps, List.Perm ps (refPairs x i j h) →
        let D := inner x i j h
        let E := price v mac lane d es ps
        |s-D| ≤ E ∧ z x i h j = ↑(scale*D) ∧ |ln2*u-scale*D| ≤ cost D E ∧
        ∀ a l err ε : ℝ, probBudget u a (scale*D) l err ε ≤ upper s D E a l err ε

def Checked (c : Code) (l : Reconverge.Labels) (q : Bool) (view : Accumulator.View)
    (fs : List Flow) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, ∃ s ∈ DeltaUse.slots q,
    LogitPath.same c q fs f s = true ∧
    let a := anchor q s
    let r := port c q s
    ∀ ys, Accumulator.Path g view false f.affine ys →
    ∀ flag, ∃ out, Follows c l flag a r ys (256+f.score) out ∧
      LogitPath.replay c l flag a r ys (256+f.score) = some out ∧
      ∀ b n t, b < CausalGrid.width q → n < count q s b → t < 256 →
      ∀ hi : row q s n t < 129, ∀ hj : col q s b n t < 129,
      Local c l q s b n t f ys flag →
      ∀ (x : Input) (h : Fin 2), x.window_size_left < 0 → x.window_size_right = 0 →
      x.softcap = 0 → x.alibi_slopes = none → x.scale_softmax = scale →
      let i : Fin 129 := ⟨_,hi⟩
      let j : Fin 129 := ⟨_,hj⟩
      finite out = visible (x.problem 0) h i j ∧
      match out with
      | .masked .. => Outcome c l g f ys flag a r out ∧ ∀ w, model w out = z x i h j
      | .matrix _ => Bound c l g f ys flag (t%64) x i j h

theorem certify {c l q view fs} (valid : decodes c l q fs)
    (score : LogitCost.Checked c l q view fs) : Checked c l q view fs := by
  intro g graph f hf
  obtain ⟨s,hs,same,pick⟩ := score g graph f hf
  refine ⟨s,hs,same,?_⟩
  intro a r ys path flag
  obtain ⟨out,link,replay,_,val⟩ := pick ys path flag
  refine ⟨out,link,replay,?_⟩
  intro b n t hb hn ht hi hj loc x h left right cap alibi value i j
  have matchBit := agrees valid graph hs hf same hb hn ht hj path.1 link loc
  have vis : visible (x.problem 0) h i j = finite out := by
    rw [matchBit]
    simp [visible,BatchAttn.problem,left,right,LogStatistic.len,i,j]
  refine ⟨vis.symm,?_⟩
  cases out with
  | masked =>
    refine ⟨val,?_⟩
    intro w
    simp [model,z,vis,finite]
  | matrix =>
    obtain ⟨es,d,len,hd,tr,run⟩ := val
    refine ⟨es,d,len,hd,tr,?_⟩
    intro v sg arg exp2 mac neg scalar field karg move mach
    obtain ⟨gainEq,size,compare⟩ := run v (t%64) (by omega) sg arg exp2 mac neg field karg move mach
    refine ⟨gainEq,size,?_⟩
    intro ps perm
    obtain ⟨err,terms⟩ := compare x i j h ps perm
    exact ⟨err,terms cap alibi value vis⟩

#print axioms certify

-- No tolerance on the finite branch can hide a flipped visibility
-- decision. Use the two non-skipped iterations of the same window.
def Disagrees (c : Code) (l : Reconverge.Labels) (n : ℕ) (x : Input) (h : Fin 2)
    (j : Fin 129) :=
  ∃ u, QueryMask.inputs c false n 0 = some u ∧ u.bypass = false ∧
    (∃ flags, QueryLink.AtUse c l u flags QueryLink.history) ∧
    ∀ flags, QueryLink.AtUse c l u flags QueryLink.history →
      ∃ out, Follows c l flags 912 169 QueryLink.history (256+169) out ∧
        ∀ w, model w out ≠ z x 0 h j

theorem wrong {c l n b} {x : Input} {h : Fin 2} {j : Fin 129}
    (left : x.window_size_left < 0) (right : x.window_size_right = 0)
    (shown : QueryLink.Shows c l n b) (bad : b ≠ decide (j ≤ 0)) :
    Disagrees c l n x h j := by
  obtain ⟨u,eq,skip,_,run⟩ := shown
  refine ⟨u,eq,skip,QueryLink.inhabitedAt _ _ _ _,?_⟩
  intro flags atUse
  obtain ⟨out,link,tag⟩ := run flags atUse
  refine ⟨out,link,LogitCost.mismatchMask out x 0 j h left right ?_⟩
  have matchTag : finite out = QueryLink.live out := by cases out <;> rfl
  rwa [matchTag,tag]

def Fault (c : Code) (l : Reconverge.Labels) :=
  ∀ (x : Input) (h : Fin 2), x.window_size_left < 0 → x.window_size_right = 0 →
    Disagrees (QueryLink.swap c) l 1 x h 0 ∧ Disagrees (QueryLink.swap c) l 0 x h 64

theorem fault {c l fs} (bad : QueryLink.Fault c l fs) : Fault c l := by
  obtain ⟨_,_,_,_,_,_,miss,_,_,extra⟩ := bad
  intro x h left right
  exact ⟨wrong left right miss (by decide),wrong left right extra (by decide)⟩

#print axioms fault
end Hcu.Attention.SelectedCost
end
