import Hcu.Check.KBias

namespace Hcu.Attention.KBias
open Raw WidePack CausalFlow
open DeltaUse (Slot)
open KVStats (steps)
open CausalK (Trace)
open CausalSource (Needs)
variable {c : Code} {g : Sync.Graph} {w i u : Nat} {r : Slot} {f : Flow}
    {a : QueueAge.Code} {xs : Hist}

-- Turn two of group zero uses the first four-word prefetch.
-- Change BOTH LSE users while keeping the affine, dP and Delta inputs.
def original : Slot := ⟨false,0,0⟩
def adjacent : Slot := ⟨false,1,0⟩
def edit (c : Code) :=
  (c.setIfInBounds 1300 (two 0x0a0868ff QBias.scaleWord)).setIfInBounds 1331 0x7c9a685b
def marker (i : Nat) := i == 1346
def through (g : Sync.Graph) :=
  let l := CausalK.proposeFor marker g .kv 0
  CausalK.validFor marker g .kv 0 l #[1346,1346,1346] &&
    (List.range 4).all fun k => CausalK.label g l k 1346 != some 1 || k == 2

def rerouted (c : Code) (a : QueueAge.Code) (labels : Reconverge.Labels) (f : Flow) (r : Slot) :=
  (Sync.graph c).any fun g =>
    let l := CausalK.proposeFor KVStats.watch g .kv 0
    let p := Iteration.reverseEdges g .kv 0 l
    CausalK.validFor KVStats.watch g .kv 0 l (KVStats.expected 0).toArray &&
    Iteration.covers g .kv 0 l p && VMHistory.bound c g a && Reconverge.accepts c labels &&
    (discover c r f).any (okAt c a labels g l 0 p f r)

def mutation (c : Code) (a : QueueAge.Code) (labels : Reconverge.Labels) (qs : List Chain) (fs : List Flow) :=
  let m := edit c
  Sync.graph m == Sync.graph c && (Sync.graph c).any through &&
    c[1300]? == some (two 0x0a0866ff QBias.scaleWord) && c[1331]? == some 0x7c9a665b &&
    !accepts m a labels qs fs && CausalFlow.accepts m qs fs labels &&
    KVStats.accepts m && initial m && fs.any fun f => f.affine == 1346 && f.bias == 199 &&
      DeltaUse.same c false original f && DeltaUse.same m false original f &&
      rerouted c a labels f original && rerouted m a labels f adjacent

theorem extract (trace : Trace g .kv 0 w u i xs) (many : 2 ≤ xs.count 1346) :
    ∃ y v, (1346::y) <:+ xs ∧ y.count 1346 = 1 ∧ Trace g .kv 0 w v 1346 y := by
  induction trace with
  | start => simp at many
  | @next i t j ys n prior node edge allow counter ih =>
    by_cases enough : 2 ≤ ys.count 1346
    · obtain ⟨a,v,seg,eq,tr⟩ := ih enough
      exact ⟨a,v,seg.trans (List.suffix_cons _ _),eq,tr⟩
    rw [List.count_cons] at many
    by_cases here : i = 1346
    · subst i
      simp only [beq_self_eq_true,ite_true] at many
      exact ⟨ys,t,List.suffix_refl _,by omega,prior⟩
    simp [here] at many
    omega

theorem second (ok : through g = true) (trace : Trace g .kv 0 w u i xs) (halt : g[i]? = some .halt) :
    ∃ y, (1346::y) <:+ xs ∧ y.count 1346 = 1 ∧ Trace g .kv 0 w 2 1346 y := by
  obtain ⟨valid,times⟩ := (Bool.and_eq_true _ _).mp ok
  have order := CausalK.ordered valid trace halt
  have many : xs.count 1346 = 3 := by
    have eq := congrArg (List.count 1346) order
    simpa [List.count_filter,marker] using eq
  obtain ⟨y,k,seg,count,hit⟩ := extract trace (by omega)
  obtain ⟨hk,_,_,v,label,prefixEq⟩ := CausalK.invariant valid hit
  have z := congrArg (List.count 1346) prefixEq
  have limit : v = 1 := by
    simp only [List.count_filter,marker,beq_self_eq_true,List.count_reverse,count] at z
    cases v with
    | zero => contradiction
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v <;> simp at z
  subst v
  have atPC := List.all_eq_true.mp times k (List.mem_range.mpr hk)
  simp only [label,bne_self_eq_false,Bool.false_or,beq_iff_eq] at atPC
  subst k
  exact ⟨y,seg,count,hit⟩

def Correction (c : Code) (g : Sync.Graph) (f : Flow) (r : Slot) :=
  ∀ t h b, t < 256 → h < 2 → b+1032 ≤ 2^64 →
  let i := row r 1 t
  Access c g r 1 t h b (addr b h i) ∧
  ∀ y, Trace g .kv 0 (t/64) 2 f.affine y →
    ∀ (α : Type) (o : Ops α) (v : CausalFlow.State α) imm neq sg cc M,
      Machine c g v imm neq o sg cc → Retires c g 0 t h b v M →
      neq QBias.negInf (M (addr b h i)) = true →
        v y f.bias 2 = o.mul (imm QBias.scaleWord) (M (addr b h i))

theorem correction {labels} (ok : rerouted c a labels f r = true)
    (safe : QueueAge.Safe a) (init : initial c = true) (ck : KVStats.Checked c)
    (hg : Sync.graph c = some g) (which : r = original ∨ r = adjacent) : Correction c g f r := by
  simp only [rerouted,hg,Option.any_some,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨clock,covered⟩,vm⟩,mask⟩,d,_,tests⟩ := ok
  simp only [Reconverge.accepts,hg] at mask
  have ex : ∀ i, Reconverge.label labels i = .full → Needs g i c := by
    intro i hi s reach
    have inv := Reconverge.invariant mask reach
    rw [hi] at inv
    exact inv
  have hr : r ∈ DeltaUse.slots false := by rcases which with rfl|rfl <;> decide +kernel
  have hn : 1 < steps 0 r.alt := by rcases which with rfl|rfl <;> decide
  have pass := verified clock (Iteration.valid clock covered) ex vm safe tests hn
  intro t h b ht hh space i
  have live : i < 129 := by
    have v := (KVHead.selection (j:=0) ht (by decide)).2.1
    rcases which with rfl|rfl <;> simp [i,row,KVStats.row,KVStats.tile,original,adjacent] <;> omega
  obtain ⟨slice,read,_⟩ := access init ck hg hr hh ht (by decide : 1 < 3) live space
  obtain ⟨d,good⟩ := pass.2.2.2 slice
  exact ⟨read,fun _ tr _ _ _ _ _ _ _ _ mach ret fin => toAffine good tr hr mach ret read fin⟩

def Fault (c : Code) (a : QueueAge.Code) (labels : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) :=
  let m := edit c
  accepts m a labels qs fs = false ∧ CausalFlow.Certified m qs fs ∧
    ∃ g f, Sync.graph c = some g ∧ Sync.graph m = some g ∧
      f ∈ fs ∧ f.affine = 1346 ∧ f.bias = 199 ∧
      DeltaUse.same c false original f = true ∧ DeltaUse.same m false original f = true ∧
      Correction c g f original ∧ Correction m g f adjacent ∧
      (∀ t, t < 256 → row original 1 t + 1 = row adjacent 1 t ∧ row adjacent 1 t < 129 ∧
        row original 1 t = DeltaUse.index false original t 1) ∧
      ∀ w i u xs, Trace g .kv 0 w u i xs → g[i]? = some .halt →
        ∃ y, (f.affine::y) <:+ xs ∧ y.count f.affine = 1 ∧ Trace g .kv 0 w 2 f.affine y

theorem fault {qs fs labels} (ok : mutation c a labels qs fs = true)
    (orig : accepts c a labels qs fs = true) (safe : QueueAge.Safe a)
    (stats : KVStats.Checked c) : Fault c a labels qs fs := by
  simp only [mutation,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Option.any_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨same,⟨g,hg,cut⟩⟩,_⟩,_⟩,reject⟩,flow⟩,operands⟩,init⟩,f,hf,
    ⟨⟨⟨⟨⟨pc,reg⟩,yes⟩,other⟩,before⟩,after⟩⟩ := ok
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true] at orig
  have hd := same.trans hg
  have mask := after
  simp only [rerouted,hd,Option.any_some,Bool.and_eq_true] at mask
  refine ⟨reject,CausalFlow.certify flow mask.1.2,g,f,hg,hd,hf,pc,reg,yes,other,
    correction before safe orig.1.1.1 stats hg (Or.inl rfl),
    correction after safe init (KVStats.certify operands) hd (Or.inr rfl),?_,?_⟩
  · intro t ht
    have l := (KVHead.selection (j:=0) ht (by decide)).2.1
    refine ⟨rfl,?_,rfl⟩
    simp [row,KVStats.row,KVStats.tile,adjacent]
    omega
  rw [pc]
  exact fun _ _ _ _ => second cut

#print axioms fault

end Hcu.Attention.KBias
