import Hcu.Check.Iteration
namespace Hcu.Attention.KBias
open Raw WidePack CausalFlow
open DeltaUse (Slot)
open Iteration (Point)
open KVStats (packet pre steps)

-- Recover a candidate from the words before a packed FMA. The
-- subsequent checks use all loop-compatible predecessors of each use.
structure Route where
  copy : Nat
  sel : Nat
  cmp : Nat
  mul : Nat
  tmp : Nat
  deriving Repr, Inhabited

def literal (r : Slot) := if r.alt then 2971 else 1069
def scalar (r : Slot) := if r.alt then 72 else 91
def lse (r : Slot) := KVHead.reg r.alt (4*r.comp+r.group)
def load (r : Slot) (n : Nat) : Point :=
  if n == 0 then ⟨KVHead.atLoad r.alt 0,0⟩ else ⟨packet (pre r.alt) r.comp,n⟩

def back (usePC : Nat) (test : Nat → Bool) :=
  ((List.range (min 96 usePC)).find? (fun d => test (usePC-1-d))).map (fun d => usePC-1-d)

def discover (c : Code) (r : Slot) (f : Flow) : Option Route := do
  let d := f.bias
  let cp ← back f.affine fun i => c[i]? == some (0x7e000300+131072*d+(d-1))
  let tag := binary 0 (d-1) (177-r.alt.toNat) 0
  let sel ← back cp fun i => fst c i / 131072 == d-1 && (fst c i)%512 == tag%512
  let tmp := (fst c sel)/512%256
  let cmp ← back sel fun i => c[i]? == some (0x7c9a0000+512*lse r+scalar r)
  let mul ← back sel fun i => c[i]? == some (two (0x0a0000ff+131072*tmp+512*lse r) QBias.scaleWord)
  return ⟨cp,sel,cmp,mul,tmp⟩

def encoded (c : Code) (r : Slot) (f : Flow) (d : Route) :=
  0 < f.bias && f.bias < 256 && d.tmp < 256 &&
  c[literal r]? == some (two (0xbe8000ff+65536*scalar r) QBias.negInf) &&
  c[d.mul]? == some (two (0x0a0000ff+131072*d.tmp+512*lse r) QBias.scaleWord) &&
  c[d.cmp]? == some (0x7c9a0000+512*lse r+scalar r) &&
  c[d.sel]? == some (binary 0 (f.bias-1) (177-r.alt.toNat) d.tmp) &&
  c[d.copy]? == some (0x7e000300+131072*f.bias+(f.bias-1))

def waited (a : QueueAge.Code) (p i : Nat) :=
  p < a.size && i < a.size && a[p]!.kind == 1 && a[i]!.refs &&& a[p]!.dest != 0

def checkLinks (c : Code) (p : CausalSource.Pred) (r : Slot) (f : Flow) (d : Route) (n : Nat) :=
  let now := fun i => Point.mk i (n+1)
  let source := load r n
  let lk := Iteration.link c p
  lk source (now d.mul) (256+lse r) &&
    lk source (now d.cmp) (256+lse r) &&
    lk ⟨literal r,0⟩ (now d.cmp) (scalar r) &&
    lk (now d.mul) (now d.sel) (256+d.tmp) &&
    lk (now d.cmp) (now d.sel) 106 &&
    lk (now d.sel) (now d.copy) (256+(f.bias-1)) &&
    lk (now d.copy) (now f.affine) (256+f.bias)


def validSlice (r : Slot) (n : Nat) := n != 0 || (r.group == 0 && r.comp == 0)
def now (n i : Nat) : Point := ⟨i,n+1⟩

def Links (c : Code) (g : Sync.Graph) (x : Nat) (r : Slot) (f : Flow) (d : Route) (n : Nat) :=
  let reach := Iteration.Reaches c g .kv x
  let src := load r n
  reach src (now n d.mul) (256+lse r) ∧ reach src (now n d.cmp) (256+lse r) ∧
    reach ⟨literal r,0⟩ (now n d.cmp) (scalar r) ∧
    reach (now n d.mul) (now n d.sel) (256+d.tmp) ∧
    reach (now n d.cmp) (now n d.sel) 106 ∧
    reach (now n d.sel) (now n d.copy) (256+(f.bias-1)) ∧
    reach (now n d.copy) (now n f.affine) (256+f.bias)

variable {c : Code} {g : Sync.Graph} {x h t w n b i j u : Nat} {r : Slot} {f : Flow} {d : Route}
    {l : CausalK.Labels} {a : QueueAge.Code} {p : CausalSource.Pred} {xs : Hist}

theorem links (v : Iteration.Valid g .kv x p) (ok : checkLinks c p r f d n = true) :
    Links c g x r f d n := by
  simp only [checkLinks,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ma,ca⟩,lit⟩,mm⟩,cc⟩,cp⟩,fin⟩ := ok
  exact ⟨Iteration.reaches v ma,Iteration.reaches v ca,Iteration.reaches v lit,Iteration.reaches v mm,
    Iteration.reaches v cc,Iteration.reaches v cp,Iteration.reaches v fin⟩

open CausalK (Trace)
open CausalSource (Needs)
variable {α : Type} {v : CausalFlow.State α} {o : Ops α} {sg : Hist → Nat → Nat}
    {cc : Hist → Bool} {imm : Nat → α} {neq : Nat → α → Bool} {M : Nat → α}

structure Machine (c : Code) (g : Sync.Graph) (v : CausalFlow.State α)
    (imm : Nat → α) (neq : Nat → α → Bool) (o : Ops α)
    (sg : Hist → Nat → Nat) (cc : Hist → Bool) : Prop extends QBias.Machine c g v imm neq o sg cc where
  lds : ∀ i y r, Arrive g i y → r < 104 → Iteration.ldsRead c i = true → sg (i::y) r = sg y r

theorem vg {z : Point} (tr : Trace g .kv x w u i xs)
    (edge : Iteration.Reaches c g .kv x z ⟨i,u⟩ (256+j)) (sem : Sem c g o v) :
    ∃ y gap, Trace g .kv x w z.turn z.pc y ∧ xs = gap ++ z.pc::y ∧
      v xs j 2 = v (z.pc::y) j 2 := by
  apply Iteration.propagate tr edge (fun a => v a j 2)
  intro i y ar keep
  simp only [Iteration.stable,QBias.stable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at keep
  exact sem.frame _ _ _ _ ar (keep.resolve_right (fun h => by omega)).1

theorem clocked (sync : VMHistory.bound c g a = true) (safe : QueueAge.Safe a)
    (ok : waited a j i = true) : DeltaUse.Synced c g i j := by
  simp only [waited,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  exact fun _ _ => VMHistory.discharged sync safe ok.1.2 ok.2

def row (r : Slot) (n t : Nat) := KVStats.row n t r.comp r.group
def addr (b h i : Nat) := KVStats.address b h i false

-- The first masked scalar load addresses the tail of the current
-- head. Later iterations use a word in the preceding vector prefetch.
def Access (c : Code) (g : Sync.Graph) (r : Slot) (n t h b p : Nat) :=
  ∃ l m, KVStats.start c g r.alt h = some (l,m) ∧
  let ptr := b+4*l
  if n = 0 then
    KVHead.live t (4*r.comp+r.group) = true ∧
    c[(load r n).pc]? = some (KVHead.word r.alt 0) ∧ p = ptr+4*KVHead.low t
  else
    ∃ off, KVStats.displacement c r.alt false r.comp = some off ∧
      let v := KVStats.addPair (KVStats.ptr ptr (n-1)) (4*KVHead.low t) 0
      ((v : Int)+off+4*r.group)%2^64 = (p : Int)

def Retires (c : Code) (g : Sync.Graph) (x t h b : Nat)
    (v : CausalFlow.State α) (M : Nat → α) :=
  ∀ r ∈ DeltaUse.slots false, ∀ n i y gap p,
    let z := load r n
    Trace g .kv x (t/64) z.turn z.pc y → Arrive g i (gap ++ z.pc::y) →
    VMHistory.Drained c gap → Access c g r n t h b p →
    v (z.pc::y) (lse r) 2 = M p

theorem size (hr : r ∈ DeltaUse.slots false) : r.group < 4 ∧ r.comp < 4 ∧ lse r < 256 := by
  obtain ⟨a,b,_⟩ := DeltaUse.limits hr
  change r.group < 4 at a
  refine ⟨a,b,?_⟩
  unfold lse KVHead.reg
  omega

def initial (c : Code) := KVHead.ops.all fun p => c[p.1]? == some p.2
theorem access (init : initial c = true) (ck : KVStats.Checked c) (graph : Sync.graph c = some g)
    (hr : r ∈ DeltaUse.slots false) (hh : h < 2) (ht : t < 256)
    (hn : n < 3) (valid : row r n t < 129) (space : b+1032 ≤ 2^64) :
    validSlice r n = true ∧ Access c g r n t h b (addr b h (row r n t)) ∧
    addr b h (row r n t)+4 ≤ b+1032 := by
  obtain ⟨g',hg,_,_,_,start,off,_⟩ := ck
  obtain rfl := Option.some.inj (graph.symm.trans hg)
  obtain ⟨group,comp,_⟩ := size hr
  have inside : addr b h (row r n t)+4 ≤ b+1032 := by unfold addr KVStats.address KVStats.stride; simp; omega
  have base := start r.alt h hh
  cases n with
  | zero =>
    change 128+KVHead.low t+16*r.comp+r.group < 129 at valid
    have z : r.comp = 0 := by omega
    have j : r.group = 0 := by omega
    refine ⟨by simp [validSlice,z,j],⟨_,_,base,?_⟩,inside⟩
    simp only [ite_true,z,j,Nat.mul_zero,Nat.add_zero]
    have matchWord : (KVHead.atLoad r.alt 0,KVHead.word r.alt 0) ∈ KVHead.ops := by
      cases r.alt <;> decide +kernel
    simp only [initial,List.all_eq_true,beq_iff_eq] at init
    refine ⟨?_,init _ matchWord,?_⟩
    · have l := (KVHead.selection (j:=0) ht (by decide)).2.1
      exact (KVHead.selection ht (j:=0) (by decide)).2.2.mpr ⟨rfl,by omega⟩
    · unfold addr KVStats.address KVStats.stride row KVStats.row KVStats.tile
      simp [z,j]; omega
  | succ n =>
    refine ⟨by simp [validSlice],⟨_,_,base,?_⟩,inside⟩
    obtain ⟨d,op,each⟩ := KVStats.packetOK (off r.alt false r.comp comp) hh ht
      comp (by exact hn) (base:=b) (by exact space)
    exact ⟨d,op,(each r.group group).1⟩

theorem observed (tr : Trace g .kv x (t/64) (n+1) i xs)
    (edge : Iteration.Reaches c g .kv x (load r n) (now n i) (256+lse r))
    (hr : r ∈ DeltaUse.slots false) (sem : Sem c g o v)
    (done : DeltaUse.Synced c g i (load r n).pc) (ret : Retires c g x t h b v M)
    (read : Access c g r n t h b (addr b h (row r n t))) :
    v xs (lse r) 2 = M (addr b h (row r n t)) := by
  obtain ⟨y,gap,prior,eq,hv⟩ := vg tr edge sem
  subst xs
  have ar := CausalPath.arrive (CausalK.base tr)
  exact hv.trans (ret r hr n i y gap _ prior ar (done gap y ar) read)

def Checked (c : Code) (g : Sync.Graph) (x : Nat) (r : Slot) (f : Flow) (d : Route) (n : Nat) :=
  encoded c r f d = true ∧ Links c g x r f d n ∧
  (∀ i ∈ [d.mul,d.cmp,d.sel,d.copy], Needs g i c) ∧
  DeltaUse.Synced c g d.mul (load r n).pc ∧ DeltaUse.Synced c g d.cmp (load r n).pc

theorem toAffine (ck : Checked c g x r f d n)
    (tr : Trace g .kv x (t/64) (n+1) f.affine xs) (hr : r ∈ DeltaUse.slots false)
    (mach : Machine c g v imm neq o sg cc) (ret : Retires c g x t h b v M)
    (read : Access c g r n t h b (addr b h (row r n t)))
    (finite : neq QBias.negInf (M (addr b h (row r n t))) = true) :
    v xs f.bias 2 = o.mul (imm QBias.scaleWord) (M (addr b h (row r n t))) := by
  obtain ⟨words,⟨ma,ca,lit,mm,flag,cp,out⟩,full,time,compare⟩ := ck
  simp only [encoded,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at words
  obtain ⟨⟨⟨⟨⟨⟨⟨_,br⟩,pr⟩,neg⟩,product⟩,test⟩,select⟩,mv⟩ := words
  have sr : scalar r < 104 := by unfold scalar; split <;> decide
  have vr := (size hr).2.2
  obtain ⟨u,_,cu,_,outEq⟩ := vg tr out mach.alu
  obtain ⟨z,_,cz,_,cpEq⟩ := vg cu cp mach.alu
  obtain ⟨q,_,cq,_,flagEq⟩ := Iteration.propagate cz flag cc (by
    intro i y ar keep
    simp only [Iteration.stable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at keep
    exact mach.flagFrame _ _ ar (keep.resolve_right (fun h => by omega)))
  obtain ⟨l,_,cl,_,litEq⟩ := Iteration.propagate cq lit (fun y => sg y (scalar r)) (by
    intro i y ar keep
    simp only [Iteration.stable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at keep
    rcases keep with ok|⟨le,op⟩
    · exact mach.scalarFrame _ _ _ ar ok
    exact mach.lds _ _ _ ar le op)
  have lhs := litEq.trans (mach.set _ _ _ QBias.negInf sr (by decide) (CausalPath.arrive (CausalK.base cl)) neg)
  have rhs := observed cq ca hr mach.alu compare ret read
  have yes : cc z = true := by
    rw [flagEq,mach.test _ _ _ _ vr sr (CausalPath.arrive (CausalK.base cq)) (full _ (by simp [now])) test,lhs,rhs]
    exact finite
  obtain ⟨m,_,cm,_,prodEq⟩ := vg cz mm mach.alu
  have arg := observed cm ma hr mach.alu time ret read
  have lo : f.bias-1 < 256 := by omega
  rw [outEq,mach.move _ _ _ _ br lo (CausalPath.arrive (CausalK.base cu)) (full _ (by simp [now])) mv,
      cpEq,mach.select _ _ _ (177-r.alt.toNat) _ lo (by omega) pr
        (CausalPath.arrive (CausalK.base cz)) (full _ (by simp [now])) select yes,
      prodEq,mach.times _ _ _ _ QBias.scaleWord pr vr (by decide)
        (CausalPath.arrive (CausalK.base cm)) (full _ (by simp [now])) product,arg]

#print axioms toAffine

def associated (c : Code) (fs : List Flow) (f : Flow) (r : Slot) :=
  DeltaUse.same c false r f || (f.mul == 0 && fs.any fun y =>
    DeltaUse.same c false r y && f.affine == y.affine && f.bias == y.bias &&
      f.score == y.score && f.gain == y.gain && f.exponential == y.exponential && f.z == y.z)

def matchTimes (g : Sync.Graph) (l : CausalK.Labels) (x : Nat) (r : Slot) (i : Nat) :=
  (List.range 4).all fun u => (CausalK.label g l u i).isNone || (0 < u && u ≤ steps x r.alt)

def tracks (c : Code) (p : CausalSource.Pred) (f : Flow) (n : Nat) :=
  let follows := fun i j reg => Iteration.link c p (now n i) (now n j) (256+reg)
  follows f.affine f.exponential f.z &&
    if f.mul == 0 then follows f.exponential f.pack f.p else
      follows f.exponential f.mul f.p && follows f.mul f.pack f.src &&
      follows f.sub f.mul f.diff && follows f.dpPC f.sub f.dp && follows f.deltaPC f.sub f.delta

def watchDot (g : Sync.Graph) (l : CausalK.Labels) (x : Nat) (f : Flow) (n : Nat) :=
  let prev := ((KVStats.expected x).take ((CausalK.label g l (n+1) f.deltaPC).getD 0))
  KVStats.watch f.deltaPC && prev.count f.deltaPC == n

def okAt (c : Code) (a : QueueAge.Code) (w : Reconverge.Labels) (g : Sync.Graph)
    (l : CausalK.Labels) (x : Nat) (p : CausalSource.Pred) (f : Flow) (r : Slot) (d : Route) :=
  encoded c r f d && [d.mul,d.cmp,d.sel,d.copy,f.affine,f.exponential,f.pack].all
    (fun i => decide (Reconverge.label w i = .full)) &&
  (f.mul == 0 || (decide (Reconverge.label w f.mul = .full) && decide (Reconverge.label w f.sub = .full))) &&
  matchTimes g l x r f.affine &&
  (List.range (steps x r.alt)).all fun n =>
    tracks c p f n && (f.mul == 0 || watchDot g l x f n) &&
    (!validSlice r n || (waited a (load r n).pc d.cmp && waited a (load r n).pc d.mul &&
      checkLinks c p r f d n))

def port (c : Code) (p : CausalSource.Pred) (g : Sync.Graph) (l : CausalK.Labels) (x : Nat)
    (f : Flow) (r : Slot) (i : Nat) :=
  matchTimes g l x r i && (List.range (steps x r.alt)).all fun n =>
    Iteration.link c p (now n f.pack) (now n i) (256+f.dst)

def consumers (f : Flow) (qs : List Chain) :=
  (qs.filter (·.transposed)).flatMap fun q =>
    (q.steps.filter (fun op => (uses op).contains (f.pack,f.dst))).map (·.pc)

def acceptsGroup (c : Code) (a : QueueAge.Code) (w : Reconverge.Labels) (g : Sync.Graph)
    (qs : List Chain) (fs : List Flow) (x : Nat) :=
  let l := CausalK.proposeFor KVStats.watch g .kv x
  let p := Iteration.reverseEdges g .kv x l
  CausalK.validFor KVStats.watch g .kv x l (KVStats.expected x).toArray &&
    Iteration.covers g .kv x l p && fs.all fun f =>
    (DeltaUse.slots false).any fun r => associated c fs f r && (discover c r f).any fun d =>
      okAt c a w g l x p f r d && (consumers f qs).all (port c p g l x f r)

def accepts (c : Code) (a : QueueAge.Code) (w : Reconverge.Labels)
    (qs : List Chain) (fs : List Flow) :=
  (Sync.graph c).any fun g => initial c && VMHistory.bound c g a &&
    fs.all (CausalFlow.encoded c qs) && (List.range 2).all (acceptsGroup c a w g qs fs)

def Clock (g : Sync.Graph) (x : Nat) (l : CausalK.Labels) :=
  CausalK.validFor KVStats.watch g .kv x l (KVStats.expected x).toArray = true

theorem turn (clock : Clock g x l) (ok : matchTimes g l x r i = true)
    (tr : Trace g .kv x w u i xs) : ∃ n, u = n+1 ∧ n < steps x r.alt := by
  obtain ⟨hu,_,_,v,lab,_⟩ := CausalK.invariant clock tr
  have test := List.all_eq_true.mp ok u (List.mem_range.mpr hu)
  simp only [lab,Option.isNone_some,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨u-1,by omega,by omega⟩

theorem ordinal (clock : Clock g x l) (ok : watchDot g l x f n = true)
    (tr : Trace g .kv x w (n+1) f.deltaPC xs) : xs.count f.deltaPC = n := by
  obtain ⟨_,_,_,v,lab,prefixEq⟩ := CausalK.invariant clock tr
  simp only [watchDot,lab,Option.getD_some,Bool.and_eq_true,beq_iff_eq] at ok
  have eq := congrArg (List.count f.deltaPC) prefixEq
  simpa [List.count_filter,ok.1] using eq.trans (by simpa using ok.2)

def SameTurn (c : Code) (g : Sync.Graph) (x n i j reg : Nat) :=
  Iteration.Reaches c g .kv x (now n i) (now n j) (256+reg)

def Path (c : Code) (g : Sync.Graph) (x : Nat) (f : Flow) (n : Nat) :=
  let link := SameTurn c g x n
  link f.affine f.exponential f.z ∧
    if f.mul = 0 then link f.exponential f.pack f.p else
      link f.exponential f.mul f.p ∧ link f.mul f.pack f.src ∧
      link f.sub f.mul f.diff ∧ link f.dpPC f.sub f.dp ∧ link f.deltaPC f.sub f.delta

theorem sameTurn (graph : Iteration.Valid g .kv x p) (ok : tracks c p f n = true) :
    Path c g x f n := by
  simp only [tracks,beq_iff_eq,Bool.and_eq_true] at ok
  refine ⟨Iteration.reaches graph ok.1,?_⟩
  by_cases dir : f.mul = 0
  · simp only [dir,↓reduceIte] at ok ⊢
    exact Iteration.reaches graph ok.2
  simp only [dir,↓reduceIte,Bool.and_eq_true] at ok ⊢
  obtain ⟨_,⟨⟨⟨ep,mp⟩,sm⟩,ds⟩,ls⟩ := ok
  exact ⟨Iteration.reaches graph ep,Iteration.reaches graph mp,Iteration.reaches graph sm,
    Iteration.reaches graph ds,Iteration.reaches graph ls⟩

def Active (c : Code) (g : Sync.Graph) (f : Flow) :=
  Needs g f.affine c ∧ Needs g f.exponential c ∧ Needs g f.pack c ∧
    (f.mul ≠ 0 → Needs g f.mul c ∧ Needs g f.sub c)

def FlowAt (c : Code) (g : Sync.Graph) (x : Nat) (r : Slot) (f : Flow) (n : Nat) :=
  Active c g f ∧ Path c g x f n ∧
    (f.mul ≠ 0 → ∀ w ys, Trace g .kv x w (n+1) f.deltaPC ys → ys.count f.deltaPC = n) ∧
    (validSlice r n = true → ∃ d, Checked c g x r f d n)

theorem verified {labels} (clock : Clock g x l) (graph : Iteration.Valid g .kv x p)
    (ex : ∀ i, Reconverge.label labels i = .full → Needs g i c)
    (sync : VMHistory.bound c g a = true) (safe : QueueAge.Safe a)
    (ok : okAt c a labels g l x p f r d = true) (hn : n < steps x r.alt) :
    FlowAt c g x r f n := by
  simp only [okAt,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨words,full⟩,extra⟩,_⟩,all⟩ := ok
  obtain ⟨⟨seq,seen⟩,live⟩ := all n hn
  refine ⟨⟨ex _ (full _ (by simp)),ex _ (full _ (by simp)),ex _ (full _ (by simp)),?_⟩,
    sameTurn graph seq,fun nz _ _ => ordinal clock (seen.resolve_left nz),?_⟩
  · intro nz
    exact ⟨ex _ (extra.resolve_left nz).1,ex _ (extra.resolve_left nz).2⟩
  intro valid
  obtain ⟨⟨ca,ma⟩,reach⟩ := live.resolve_left (by simp [valid])
  exact ⟨d,words,links graph reach,fun i hi => ex i (full i (by simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp)),
    clocked sync safe ma,clocked sync safe ca⟩

def Seen (g : Sync.Graph) (x w n i : Nat) (ys xs : Hist) :=
  Trace g .kv x w (n+1) i ys ∧ (i::ys) <:+ xs

theorem fetch {op : Op} (sem : Sem c g o v) (trace : Trace g .kv x w (n+1) j xs)
    (link : SameTurn c g x n i j u) (full : Needs g i c) (port : Nat)
    (word : decodes c i u port op = true) :
    ∃ y, Seen g x w n i y xs ∧ v xs u port = applyOp o (v y) op := by
  obtain ⟨y,gap,tr,eq,reg⟩ := Iteration.propagate trace link (fun z => v z u port) (by
    intro i y ar keep
    simp only [Iteration.stable,QBias.stable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at keep
    exact sem.frame _ _ _ _ ar (keep.resolve_right (fun h => by omega)).1)
  exact ⟨y,⟨tr,gap,eq.symm⟩,reg.trans (sem.write _ _ _ _ _ (CausalPath.arrive (CausalK.base tr)) full word)⟩

theorem earlier {ys} (h : Seen g x w n i ys xs) : ys <:+ xs :=
  (List.suffix_cons i ys).trans h.2

theorem prob {qs} (sem : Sem c g o v)
    (words : CausalFlow.encoded c qs f = true)
    (tr : Trace g .kv x w (n+1) i xs)
    (full : Active c g f)
    (aff : SameTurn c g x n f.affine f.exponential f.z)
    (exp : SameTurn c g x n f.exponential i f.p) :
    ∃ y, Seen g x w n f.affine y xs ∧ v xs f.p 2 = probability o v f y := by
  simp only [CausalFlow.encoded,Bool.and_eq_true] at words
  obtain ⟨e,seen,eq⟩ := fetch sem tr exp full.2.1 2 words.1.2
  obtain ⟨y,ar,fm⟩ := fetch sem seen.1 aff full.1 2 words.1.1.2
  exact ⟨y,⟨ar.1,ar.2.trans (earlier seen)⟩,eq.trans (congrArg o.exp2 fm)⟩

-- For a dV input the probability reaches the conversion directly.
-- The dK alternative retains the dynamic instance of dP, plus
-- the load occurrence and its order relative to subtraction.
def Value (c : Code) (g : Sync.Graph) (x w n : Nat) (f : Flow) (o : Ops α)
    (v : CausalFlow.State α) (ys a : Hist) :=
  let p := probability o v f a
  if f.mul = 0 then v ys f.dst f.half = o.convert p else
    ∃ sub dp l gap, Seen g x w n f.sub sub ys ∧ Seen g x w n f.dpPC dp sub ∧
      Trace g .kv x w (n+1) f.deltaPC l ∧ l.count f.deltaPC = n ∧
      sub = gap ++ f.deltaPC::l ∧ VMHistory.Drained c gap ∧
      v ys f.dst f.half = o.convert (o.mul
        (o.sub (v (f.dpPC::dp) f.dp 2) (v (f.deltaPC::l) f.delta 2)) p)

theorem value {qs} (sem : Sem c g o v)
    (words : CausalFlow.encoded c qs f = true)
    (tr : Trace g .kv x w (n+1) i xs) (ok : FlowAt c g x r f n)
    (pack : SameTurn c g x n f.pack i f.dst)
    (ready : f.mul ≠ 0 → DeltaUse.Synced c g f.sub f.deltaPC) :
    ∃ a, Seen g x w n f.affine a xs ∧ Value c g x w n f o v xs a := by
  obtain ⟨active,⟨aff,seq⟩,order,_⟩ := ok
  have bits := words
  simp only [CausalFlow.encoded,Bool.and_eq_true] at bits
  obtain ⟨y,hp,out⟩ := fetch sem tr pack active.2.2.1 _ bits.1.1.1
  change v xs f.dst f.half = o.convert (v y f.src 2) at out
  by_cases dir : f.mul = 0
  · simp only [dir,beq_self_eq_true,↓reduceIte,beq_iff_eq] at seq bits
    obtain ⟨a,ha,eq⟩ := prob sem words hp.1 active aff seq
    refine ⟨a,⟨ha.1,ha.2.trans (earlier hp)⟩,?_⟩
    simp only [Value,dir,↓reduceIte,out,bits.2,eq]
  simp only [dir,↓reduceIte] at seq
  simp only [show (f.mul == 0) = false by simp [dir],Bool.false_eq_true,
    ↓reduceIte,Bool.and_eq_true] at bits
  obtain ⟨ep,mp,sm,ds,ls⟩ := seq
  obtain ⟨fm,fs⟩ := active.2.2.2 dir
  obtain ⟨m,hm,prodEq⟩ := fetch sem hp.1 mp fm _ bits.2.1.1.2
  obtain ⟨a,ha,probEq⟩ := prob sem words hm.1 active aff ep
  obtain ⟨sub,hs,subEq⟩ := fetch sem hm.1 sm fs _ bits.2.1.1.1
  obtain ⟨dp,back,td,eqD,vd⟩ := vg hs.1 ds sem
  obtain ⟨l,gap,tl,eqL,vl⟩ := vg hs.1 ls sem
  have ar : Arrive g f.sub (gap ++ f.deltaPC::l) :=
    eqL ▸ CausalPath.arrive (CausalK.base hs.1)
  have mpart := (earlier hm).trans (earlier hp)
  refine ⟨a,⟨ha.1,ha.2.trans mpart⟩,?_⟩
  simp only [Value,dir,↓reduceIte]
  refine ⟨sub,dp,l,gap,⟨hs.1,hs.2.trans mpart⟩,⟨td,back,eqD.symm⟩,tl,order dir _ _ tl,
    eqL,ready dir gap l ar,?_⟩
  simp only [applyOp] at prodEq subEq
  rw [out,prodEq,probEq,subEq,vd,vl]
  rfl

#print axioms value

def Linked (g : Sync.Graph) (x t h b db n : Nat) (r : Slot) (f : Flow)
    (v : CausalFlow.State α) (imm : Nat → α) (o : Ops α) (M D : Nat → α) (ys a : Hist) :=
  let i := row r n t
  let p := o.exp2 (o.fma (v a f.score 2) (v a f.gain 2)
    (o.mul (imm QBias.scaleWord) (M (addr b h i))))
  probability o v f a = p ∧
  if f.mul = 0 then v ys f.dst f.half = o.convert p else
    ∃ sub dp, Seen g x (t/64) n f.sub sub ys ∧ Seen g x (t/64) n f.dpPC dp sub ∧
      v ys f.dst f.half = o.convert (o.mul
        (o.sub (v (f.dpPC::dp) f.dp 2) (D (DeltaUse.addr db h i))) p)

theorem linked {fs db D log ys z}
    (ok : FlowAt c g x r f n) (hr : r ∈ DeltaUse.slots false)
    (matchOK : associated c fs f r = true)
    (mach : Machine c g v imm neq o sg cc)
    (ret : Retires c g x t h b v M) (delta : DeltaUse.Retires c g false t h db v D log)
    (slice : validSlice r n = true)
    (acc : Access c g r n t h b (addr b h (row r n t)))
    (dot : DeltaUse.Access c g false r t h n db (DeltaUse.addr db h (row r n t)))
    (finite : neq QBias.negInf (M (addr b h (row r n t))) = true)
    (seg : ys <:+ log) (aff : Seen g x (t/64) n f.affine z ys)
    (evaluated : Value c g x (t/64) n f o v ys z) :
    Linked g x t h b db n r f v imm o M D ys z := by
  obtain ⟨d,pass⟩ := ok.2.2.2 slice
  have reg := toAffine pass aff.1 hr mach ret acc finite
  have eq : probability o v f z = o.exp2 (o.fma (v z f.score 2) (v z f.gain 2)
      (o.mul (imm QBias.scaleWord) (M (addr b h (row r n t))))) := by
    unfold probability; rw [reg]
  refine ⟨eq,?_⟩
  rw [← eq]
  by_cases dir : f.mul = 0
  · simpa only [Value,dir,↓reduceIte] using evaluated
  simp only [Value,dir,↓reduceIte] at evaluated ⊢
  obtain ⟨sub,dp,l,gap,ss,sd,_,order,whereAt,time,final⟩ := evaluated
  have same : DeltaUse.same c false r f = true := by simpa [associated,dir] using matchOK
  simp only [DeltaUse.same,Bool.and_eq_true,beq_iff_eq] at same
  have pc := same.1.1.2
  have dst := same.1.2
  have subpart := ss.2.trans seg
  rw [whereAt,pc] at subpart
  rw [pc] at order
  have mem := delta r hr l (DeltaUse.addr db h (row r n t)) _ gap subpart time (by rw [order]; exact dot)
  refine ⟨sub,dp,ss,sd,?_⟩
  rw [final,pc,dst,mem]

#print axioms linked

theorem occurrence {z y} (tr : Trace g .kv x w u i xs) (sub : (z::y) <:+ xs) :
    ∃ n, Trace g .kv x w n z y := by
  obtain ⟨gap,eq⟩ := sub
  induction tr generalizing gap with
  | start => simp at eq
  | next p _ _ _ _ ih =>
    cases gap with
    | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,p⟩
    | cons _ gap =>
      simp only [List.cons_append,List.cons.injEq] at eq
      exact ih _ eq.2

theorem member {qs : List Chain} {q : Chain} {op : Step} (mem : q ∈ qs)
    (trans : q.transposed = true) (step : op ∈ q.steps) (pair : (f.pack,f.dst) ∈ uses op) :
    op.pc ∈ consumers f qs := by
  exact List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨mem,trans⟩,
    List.mem_map.mpr ⟨op,List.mem_filter.mpr ⟨step,List.contains_iff_mem.mpr pair⟩,rfl⟩⟩

open OutputGrid (Complete Ready scheduled)

def Post (c : Code) (g : Sync.Graph) (x t h : Nat) (r : Slot) (f : Flow) (n : Nat)
    (log ys : Hist) :=
  ∀ (α : Type) (o : Ops α) (v : CausalFlow.State α) imm neq sg cc,
    Machine c g v imm neq o sg cc →
    ∃ a, Seen g x (t/64) n f.affine a ys ∧ Value c g x (t/64) n f o v ys a ∧
    ∀ b db, b+1032 ≤ 2^64 → db+2048 ≤ 2^64 →
      let i := row r n t
      i < 129 →
      Access c g r n t h b (addr b h i) ∧ addr b h i+4 ≤ b+1032 ∧
      DeltaUse.Access c g false r t h n db (DeltaUse.addr db h i) ∧
      ∀ M D, Retires c g x t h b v M → DeltaUse.Retires c g false t h db v D log →
        neq QBias.negInf (M (addr b h i)) = true →
        Linked g x t h b db n r f v imm o M D ys a

def Schedule (c : Code) (qs : List Chain) (fs : List Flow) :=
  ∃ g, Sync.graph c = some g ∧ Ready c g .kv ∧
    ∀ logs, Complete c g .kv logs →
    ∀ h x t, h < 2 → x < 2 → t < 256 →
    let log := (scheduled logs h x t).hist
    ∀ chain ∈ qs, chain.transposed = true → ∀ op ∈ chain.steps,
    ∀ pair ∈ uses op, ∀ half ∈ [0,1], ∃ f ∈ fs, f.pack = pair.1 ∧ f.dst = pair.2 ∧ f.half = half ∧
      ∃ r ∈ DeltaUse.slots false, associated c fs f r = true ∧
      ∀ ys, (op.pc::ys) <:+ log → ∃ n, n < steps x r.alt ∧
        Trace g .kv x (t/64) (n+1) op.pc ys ∧ Post c g x t h r f n log ys

theorem atGroup {w qs fs} (ok : acceptsGroup c a w g qs fs x = true)
    (ex : ∀ i, Reconverge.label w i = .full → Needs g i c)
    (sync : VMHistory.bound c g a = true) (safe : QueueAge.Safe a)
    (hf : f ∈ fs) (portOK : i ∈ consumers f qs) :
    ∃ r ∈ DeltaUse.slots false, associated c fs f r = true ∧
      ∀ u ys, Trace g .kv x t u i ys → ∃ n, u = n+1 ∧ n < steps x r.alt ∧
      FlowAt c g x r f n ∧ SameTurn c g x n f.pack i f.dst := by
  simp only [acceptsGroup,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Option.any_eq_true] at ok
  obtain ⟨⟨clock,edges⟩,rules⟩ := ok
  have graph := Iteration.valid clock edges
  obtain ⟨r,mem,assoc,d,_,tests,ports⟩ := rules f hf
  refine ⟨r,mem,assoc,?_⟩
  intro u ys tr
  have ready := ports i portOK
  simp only [port,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ready
  obtain ⟨n,eq,hn⟩ := turn clock ready.1 tr
  exact ⟨n,eq,hn,verified clock graph ex sync safe tests hn,Iteration.reaches graph (ready.2 _ hn)⟩

set_option maxHeartbeats 800000 in
theorem schedule {w qs fs bs}
    (ok : accepts c a w qs fs = true) (m : Reconverge.accepts c w = true)
    (safe : QueueAge.Safe a) (sync : DeltaUse.binds c a fs = true)
    (stats : KVStats.Checked c) (work : WaveMachine.Certified c .kv bs)
    (flow : CausalFlow.Certified c qs fs) : Schedule c qs fs := by
  obtain ⟨g,hg,each⟩ := flow
  have ready := OutputGrid.ready work hg
  simp only [Reconverge.accepts,hg] at m
  have ex : ∀ i, Reconverge.label w i = .full → Needs g i c := by
    intro i hi s reach
    have inv := Reconverge.invariant m reach
    rw [hi] at inv
    exact inv
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨init,bound⟩,_⟩,group⟩ := ok
  refine ⟨g,hg,ready,?_⟩
  intro logs run h x t hh hx ht log chain hc trans op ho z hz half halfOK
  obtain ⟨f,hf,pack,dst,he,words,_⟩ := each chain hc trans op ho z hz half halfOK
  have portOK := member (f:=f) hc trans ho (by rw [pack,dst]; exact hz)
  obtain ⟨r,hr,assoc,choose⟩ := atGroup (t:=t/64) (group x hx) ex bound safe hf portOK
  refine ⟨f,hf,pack,dst,he,r,hr,assoc,?_⟩
  intro ys hit
  obtain ⟨trace,_⟩ := ready.2 logs run h x t hh hx ht
  obtain ⟨u,path⟩ := occurrence trace hit
  obtain ⟨n,rfl,hn,pass,wire⟩ := choose u ys path
  refine ⟨n,hn,path,?_⟩
  intro α o v imm neq sg cc mach
  obtain ⟨z,seen,formula⟩ := value mach.alu words path pass wire (DeltaUse.waited sync safe hg hf)
  refine ⟨z,seen,formula,?_⟩
  intro b db space fits i live
  have small : n < 3 := by unfold steps at hn; split at hn <;> omega
  obtain ⟨slice,read,inside⟩ := access init stats hg hr hh ht small live space
  have d := (DeltaUse.read (q:=false) (x:=x) (n:=n) (b:=db) stats hg hr hh ht hx hn fits).1
  refine ⟨read,inside,d,?_⟩
  intro M D ret delta yes
  exact linked pass hr assoc mach ret delta slice read d yes ((List.suffix_cons op.pc ys).trans hit) seen formula

#print axioms schedule

end Hcu.Attention.KBias
