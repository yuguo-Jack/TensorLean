import Hcu.Check.QueryMask

namespace Hcu.Attention.QueryPanel
open Raw WidePack CausalSource CausalFlow DynamicChain
open DeltaUse (Slot)

-- B operands of direct (QK and dP) MMACs. The final MMAC PC fixes
-- the slot, independently of the addressing and comparison slices.
def finish (dp : Bool) (s : Slot) :=
  if dp then DeltaUse.dp true s else LogitPath.anchor true s

def offset (s : Slot) (p : Nat) := 4096*(p/2)+1024*(s.group%4)
def ds (r off : Nat) := two (0xd9fe0000+off) (16777216*r+214)

def step (c : Code) (s : Slot) (p : Nat) (op : Step) :=
  op.readReg+4 ≤ 256 && op.b == op.readReg+2*(p%2) &&
  c[op.readPC]? == some (ds op.readReg (offset s p))

def fits (c : Code) (s : Slot) (dp : Bool) (q : Chain) :=
  !q.transposed && q.steps.length == 8 &&
  q.steps.getLast?.any (fun r => r.pc == finish dp s) &&
  (List.range 8).all (fun p => q.steps[p]?.any (step c s p))

-- Local vector/scalar definitions for v214 (LDS read base) and
-- v217 (producer's row). The relative origin of each 4 KiB packet
-- is supplied separately, as are liveness between these instructions
-- and the retirement semantics of each buffer-to-LDS copy.
def index (c : Code) (a : Bool) (t : Nat) : Option (Nat × Nat) := do
  let atPC := fun i j => if a then j else i
  guard (c[2]? == some 0x7eb40500 &&
    c[atPC 485 2401]? == some 0x24100084 &&
    c[atPC 491 2405]? == some (two 0x261010ff 0x3f0) &&
    c[atPC 496 2409]? == some 0x69ac1080 &&
    c[atPC 661 2552]? == some 0x24060082 &&
    c[atPC 667 2558]? == some 0x260606bc &&
    c[atPC 672 2561]? == some (atPC 0x69b20601 0x69b2060a))
  let f ← CausalChoice.slice c [(90,64*(t/64))] [atPC 655 2553]
  let w ← CausalGrid.get f (atPC 1 10) 0
  return (((t <<< 4) &&& 0x3f0),(w+((t <<< 2) &&& 60))%radix)

def check (c : Code) (qs : List Chain) :=
  ([false,true].all fun a => (List.range 256).all fun t =>
    index c a t == some (16*(t%64),Fetch.bufferRow false 0 t)) &&
  (DeltaUse.slots true).all fun s => [false,true].all fun dp =>
    (qs.any (fits c s dp)) && (qs.all fun q =>
      !(q.steps.getLast?.any fun r => r.pc == finish dp s) || fits c s dp q)

def edit (c : Code) := c.setIfInBounds 896 (ds 9 13312)
def mutation (c : Code) (qs : List Chain) :=
  c[896]? == some (ds 9 12288) && Sync.graph (edit c) == Sync.graph c &&
    !check (edit c) qs && QueryMask.check (edit c)

variable {c : Code} {g : Sync.Graph} {qs : List Chain} {s : Slot} {dp : Bool}
  {mode : Loading} {q : Chain} {p t k : Nat} {op : Step}

def peer (s : Slot) (t k : Nat) := Lanes.rightLane (t%64) s.comp k
def producer (s : Slot) (t k : Nat) := 64*(s.group%4)+peer s t k
def elem (p k : Nat) := 4*(p%2)+k%4

theorem address (ok : check c qs = true) (hs : s ∈ DeltaUse.slots true)
    (ht : t < 256) (_hp : p < 8) (hk : k < 16) (n : Nat) :
    let u := producer s t k
    let b := peer s t k
    u < 256 ∧ b < 64 ∧
    ∃ rd i j, index c s.alt (64*(t/64)+b) = some (rd,i) ∧
      index c s.alt u = some (16*b,j) ∧
      QueryMask.stop s.alt n-64+j = QueryMask.key s n t ∧
      offset s p+rd+2*elem p k = 4096*(p/2)+16*u+2*elem p k ∧
      Fetch.bufferCol false (p/2) u + elem p k = 32*(p/2)+8*(k/4)+elem p k := by
  have hd := (DeltaUse.limits hs).2.1
  have idx := (Bool.and_eq_true ..).mp ok |>.1
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at idx
  have get := idx s.alt (by cases s.alt <;> simp)
  let b := peer s t k
  let u := producer s t k
  have hb : b < 64 := by unfold b peer Lanes.rightLane; omega
  have hu : u < 256 := by change 64*(s.group%4)+b < 256; omega
  have hr := get (64*(t/64)+b) (by omega)
  have hw := get u hu
  rw [show (64*(t/64)+b)%64 = b by omega] at hr
  rw [show u%64 = b by change (64*(s.group%4)+b)%64 = b; omega] at hw
  refine ⟨hu,hb,_,_,_,hr,hw,?_,?_,?_⟩
  · have row := Lanes.direct (t%64) s.comp (s.group%4) (p%4) k (by omega) hd
      (by omega) (by omega) hk
    exact congrArg (QueryMask.stop s.alt n-64+·) row.2.2.2.2.2.2.2
  · change offset s p+16*b+2*elem p k = 4096*(p/2)+16*(64*(s.group%4)+b)+2*elem p k
    unfold offset
    omega
  · simp only [Fetch.bufferCol,Bool.false_eq_true,↓reduceIte]
    have eq : producer s t k / 16 % 4 = k/4 := by
      unfold producer peer Lanes.rightLane
      omega
    rw [eq]

-- Return ONE actual occurrence of ds_read for both registers in
-- every lane. No choosing a different iteration per halfword.
theorem transport {x : Hist}
    (reach : Reaches g c (fixed op.pc op.b 2 op.readPC)) (arr : Arrive g op.pc x) :
    ∃ y, Prior g x op.readPC y ∧ Needs g op.readPC c ∧
      ∀ {α : Type} {o : Ops α} {v : Wave α}, (∀ l, l < 64 → Sem c g o (v l)) →
        ∀ l j h, l < 64 → j < 2 →
          v l x (op.b+j) h = v l (op.readPC::y) (op.b+j) h := by
  obtain ⟨i,gap,y,src,full,eq,ok⟩ := reach x arr
  change (i == op.readPC) = true at src
  have e := beq_iff_eq.mp src
  subst i
  refine ⟨y,⟨earlier arr eq,gap,eq⟩,full rfl,?_⟩
  clear reach full
  change ∀ k ∈ gap, ∀ j, j < 2 → preserved c k (256+op.b+j) = true at ok
  subst x
  intro α o v sem l j h hl hj
  suffices aux : ∀ a pc, Arrive g pc (a ++ op.readPC::y) →
      (∀ k ∈ a, preserved c k (256+op.b+j) = true) →
      v l (a ++ op.readPC::y) (op.b+j) h = v l (op.readPC::y) (op.b+j) h
    from aux gap _ arr (fun k h => ok k h j hj)
  intro a
  induction a with
  | nil => intros; rfl
  | cons u a ih =>
    intro pc path safe
    have prev : Arrive g u (a ++ op.readPC::y) := earlier path (a:=[]) rfl
    rw [List.cons_append,(sem l hl).frame u _ _ _ prev (by
      rw [← Nat.add_assoc]; exact safe u (by simp))]
    exact ih u prev (fun k h => safe k (List.mem_cons_of_mem _ h))

-- M y byte denotes the retired LDS view at this specific read.
-- Address formation from v214 and visibility of prior writes are
-- distinct obligations. This interface specifies only the read.
def Read128 {α : Type} (v : Wave α) (M : Hist → Nat → α)
    (y : Hist) (pc reg off : Nat) :=
  ∀ b d h, b < 64 → d < 4 → h < 2 →
    v b (pc::y) (reg+d) h = M y (off+16*b+4*d+2*h)

def Supplied (c : Code) (g : Sync.Graph) (s : Slot) (p : Nat) (op : Step) :=
  c[op.readPC]? = some (ds op.readReg (offset s p)) ∧
  ∀ x, Arrive g op.pc x → ∃ y, Prior g x op.readPC y ∧ Needs g op.readPC c ∧
    ∀ {α : Type} {o : Ops α} {v : Wave α}, (∀ l, l < 64 → Sem c g o (v l)) →
    ∀ M, Read128 v M y op.readPC op.readReg (offset s p) →
    ∀ t k, t < 256 → k < 16 →
      ((pairs v x op.a op.b (t%64) s.comp)[k]?).map Prod.snd =
        some (M y (4096*(p/2)+16*producer s t k+2*elem p k))

theorem supply (ok : check c qs = true) (hs : s ∈ DeltaUse.slots true)
    (hp : p < 8) (hit : step c s p op = true)
    (reach : Reaches g c (fixed op.pc op.b 2 op.readPC)) :
    Supplied c g s p op := by
  simp only [step,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨_,bind⟩,word⟩ := hit
  refine ⟨word,?_⟩
  intro x arr
  obtain ⟨y,earlier,full,frame⟩ := transport (op:=op) reach arr
  refine ⟨y,earlier,full,?_⟩
  intro α o v sem M retire t k ht hk
  obtain ⟨_,hb,rd,i,j,idx,_,_,addr,_⟩ := address ok hs ht hp hk 0
  have low := frame sem (peer s t k) (k%4/2) (k%2) hb (by omega)
  have lds := retire (peer s t k) (2*(p%2)+k%4/2) (k%2) hb (by omega) (by omega)
  rw [show op.readReg + (2*(p%2)+k%4/2) = op.b + k%4/2 by omega] at lds
  have base := ((Bool.and_eq_true ..).mp ok).1
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at base
  have same := base s.alt (by cases s.alt <;> simp) (64*(t/64)+peer s t k) (by omega)
  rw [idx] at same
  have addr0 : rd = 16*peer s t k := by
    rw [(Prod.mk.inj (Option.some.inj same)).1]; congr 1; omega
  have adr : offset s p+16*peer s t k+4*(2*(p%2)+k%4/2)+2*(k%2) =
      4096*(p/2)+16*producer s t k+2*elem p k := by
    rw [← addr,addr0]
    unfold elem
    omega
  rw [adr] at lds
  simp only [pairs,List.getElem?_map,List.getElem?_range,hk,Option.map_some]
  exact congrArg some (low.trans lds)

def Checked (c : Code) (qs : List Chain) :=
  ∀ g, Sync.graph c = some g → ∀ s ∈ DeltaUse.slots true, ∀ dp,
    (∃ q ∈ qs, ∃ r, q.steps.getLast? = some r ∧ r.pc = finish dp s) ∧
    ∀ q ∈ qs, ∀ r, q.steps.getLast? = some r → r.pc = finish dp s →
      q.transposed = false ∧ q.steps.length = 8 ∧
      ∀ p, p < 8 → ∃ op, q.steps[p]? = some op ∧ Supplied c g s p op ∧
      ∀ t k n, t < 256 → k < 16 →
        let u := producer s t k
        u < 256 ∧ ∃ j, index c s.alt u = some (16*peer s t k,j) ∧
          QueryMask.stop s.alt n-64+j = QueryMask.key s n t ∧
          Fetch.bufferCol false (p/2) u + elem p k = 32*(p/2)+8*(k/4)+elem p k

theorem certify (ok : check c qs = true) (src : CausalSource.Certified mode true c qs) :
    Checked c qs := by
  obtain ⟨g,graph,_,_,allEdges,_⟩ := src
  intro g' graph' s hs dp
  rw [graph] at graph'
  cases graph'
  have test := List.all_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true ..).mp ok).2 s hs)
    dp (by cases dp <;> simp)
  obtain ⟨existsChain,each⟩ := (Bool.and_eq_true ..).mp test
  constructor
  · obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp existsChain
    refine ⟨q,hq,?_⟩
    cases last : q.steps.getLast? with
    | none => simp [fits,last] at hit
    | some r =>
      simp only [fits,last,Bool.and_eq_true,Option.any_some,beq_iff_eq] at hit
      exact ⟨r,rfl,hit.1.2⟩
  intro q hq r last endPC
  have fit := List.all_eq_true.mp each q hq
  simp [last,endPC,fits] at fit
  refine ⟨fit.1.1,fit.1.2,?_⟩
  intro p hp
  have val := fit.2 p hp
  cases e : q.steps[p]? with
  | none => simp [e] at val
  | some op =>
    simp [e] at val
    have mem := List.mem_of_getElem? e
    obtain ⟨pr,edge⟩ := requestsFor (trans:=q.transposed) (prev:=none) (mode:=mode) (c:=c) mem
    have reach : Reaches g c (fixed op.pc op.b 2 op.readPC) := by
      apply allEdges
      exact List.mem_flatMap.mpr ⟨q,hq,edge _ (by simp [inputs])⟩
    refine ⟨op,rfl,supply ok hs hp val reach,?_⟩
    intro t k n ht hk
    obtain ⟨hu,_,_,_,j,_,hw,row,_,col⟩ := address ok hs ht hp hk n
    exact ⟨hu,j,hw,row,col⟩

-- The same mask and graph can accompany a wrong B fetch. With a
-- packet whose word equals its byte index, lane zero of PC 896
-- exposes the discrepancy directly, without a numerical tolerance.
def Fault (c : Code) (qs : List Chain) :=
  Sync.graph (edit c) = Sync.graph c ∧ QueryMask.check (edit c) = true ∧
  check (edit c) qs = false ∧
  c[896]? = some (ds 9 12288) ∧ (edit c)[896]? = some (ds 9 13312) ∧
  fst c 896 % 65536 ≠ fst (edit c) 896 % 65536

theorem fault (bad : mutation c qs = true) : Fault c qs := by
  simp only [mutation,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at bad
  obtain ⟨⟨⟨old,same⟩,fail⟩,mask⟩ := bad
  have atPC : 896 < c.size := (getElem?_eq_some_iff.mp old).choose
  have changed : (edit c)[896]? = some (ds 9 13312) := by
    simp [edit,Array.setIfInBounds,atPC]
  refine ⟨same,mask,fail,old,changed,?_⟩
  simp only [fst,old,changed,Option.getD_some]
  decide

#print axioms certify
#print axioms fault
end Hcu.Attention.QueryPanel
