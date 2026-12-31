import Hcu.Check.VMHistory
import Hcu.Check.KVStats

namespace Hcu.Attention.DeltaUse

open Raw WidePack CausalFlow
open CausalPath (Kind)
open OutputGrid (Ready Complete scheduled Logs)
open KVStats (steps packet expected watch)

-- Identify the component of a four-register dP accumulator from its
-- actual MMAC destination. The scalar delta source is checked against
-- this independent index, not taken from the subtraction.
structure Slot where
  alt : Bool
  group : Nat
  comp : Nat
  deriving Inhabited, Repr, DecidableEq

def slots (q : Bool) := [false,true].flatMap fun a =>
  (List.range (if q then 8 else 4)).flatMap fun m =>
    (List.range 4).map fun b => Slot.mk a m b
def dp (q : Bool) (r : Slot) :=
  (if q then 1199+1890*r.alt.toNat else 1575+1902*r.alt.toNat)+r.group
def site (r : Slot) : QueryStats.Site := ⟨r.alt,decide (4 ≤ r.group)⟩
def issue (q : Bool) (r : Slot) :=
  if q then QueryStats.dot (site r) else packet (KVStats.dot r.alt) r.comp
def dst (q : Bool) (r : Slot) :=
  if q then 215+(site r).second.toNat else
    (if r.comp == 3 then 6-r.alt.toNat else (if r.alt then 130 else 143)-4*r.comp)+r.group
def matchesDP (c : Code) (q : Bool) (r : Slot) (s : Flow) :=
  let w := fst c (dp q r)
  matrix w && s.dpPC == dp q r && s.dp == w%256 + r.comp && s.mul != 0
def same (c : Code) (q : Bool) (r : Slot) (s : Flow) :=
  matchesDP c q r s && s.deltaPC == issue q r && s.delta == dst q r &&
    (!q || s.bias/2 == 97+(site r).second.toNat)
def accepts (c : Code) (q : Bool) (fs : List Flow) :=
  let gs := fs.filter fun s => s.mul != 0
  (!q || fs.all (fun s => s.mul != 0)) && gs.length == (slots q).length &&
    (slots q).all (fun r => gs.any (same c q r)) &&
    gs.all fun s => (slots q).any fun r => same c q r s

def k (q : Bool) := if q then Kind.dq else Kind.kv
def index (q : Bool) (r : Slot) (t n : Nat) :=
  if q then QueryStats.row (site r) t else KVStats.row n t r.comp r.group

def addr (base h i : Nat) := base + (1024*h+4*i)

-- Retired single-word and four-word VM reads. The only value used
-- below is the memory image at the evaluated operand plus component.
-- The register file may be instantiated by a numerical or symbolic ISA.
def Access (c : Code) (g : Sync.Graph) (q : Bool) (r : Slot) (t h n base p : Nat) :=
  if q then
    ∃ l m u, QueryStats.Scalar.outcome c g h r.alt 0 256 = some (l,m) ∧
      QueryStats.pointer c (site r) true t = some u ∧
      Address.Holds (QueryStats.Scalar.bind base m) u p
  else
    ∃ l m off, KVStats.start c g r.alt h = some (l,m) ∧
      KVStats.displacement c r.alt true r.comp = some off ∧
      let ptr := KVStats.ptr (KVStats.addPair base (4*m) 0) n
      let v := KVStats.addPair ptr (4*KVHead.low t) 0
      ((v : Int)+off+4*r.group)%2^64 = (p : Int)

def count (q : Bool) (r : Slot) (x : Nat) := if q then 1 else steps x r.alt

variable {q : Bool} {c : Code} {g : Sync.Graph} {r : Slot} {x h t b n : Nat}
    {xs : Hist} {fs : List Flow}

theorem limits (mem : r ∈ slots q) :
    r.group < (if q then 8 else 4) ∧ r.comp < 4 ∧ site r ∈ QueryStats.sites := by
  unfold slots at mem
  obtain ⟨a,_,e⟩ := List.mem_flatMap.mp mem
  obtain ⟨m,hm,e⟩ := List.mem_flatMap.mp e
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
  refine ⟨List.mem_range.mp hm,List.mem_range.mp hj,?_⟩
  suffices ∀ z : QueryStats.Site, z ∈ QueryStats.sites from this _
  rintro ⟨(_|_),(_|_)⟩ <;> decide

theorem earlierCount {i l} (s : (i::l) <:+ xs) : l.count i < xs.count i := by
  obtain ⟨u,eq⟩ := s
  rw [← eq,List.count_append,List.count_cons_self]; omega

theorem histogram (mem : r ∈ slots false) (hx : x < 2)
    (xsOK : xs.reverse.filter watch = expected x) :
    xs.count (issue false r) = steps x r.alt := by
  have hb := (limits mem).2.1
  have named : watch (issue false r) = true ∧
      (expected x).count (issue false r) = steps x r.alt := by
    suffices ∀ i : Fin 2, ∀ a : Bool, ∀ b : Fin 4,
        let pc := packet (KVStats.dot a) b
        watch pc = true ∧ (expected i).count pc = steps i a from this ⟨_,hx⟩ r.alt ⟨_,hb⟩
    decide +kernel
  rw [← named.2,← xsOK,List.count_filter,List.count_reverse]
  exact named.1

#print axioms histogram

def Checked (c : Code) (q : Bool) :=
  if q then QueryStats.Checked c ∧ QueryStats.Scalar.Addressed c else KVStats.Checked c

theorem read (ck : Checked c q) (graph : Sync.graph c = some g)
    (mem : r ∈ slots q) (hh : h < 2) (ht : t < 256) (hx : x < CausalPath.bound (k q))
    (hn : n < count q r x) (space : b+2048 ≤ 2^64) :
    let i := index q r t n
    Access c g q r t h n b (addr b h i) ∧ i < 256 ∧ addr b h i+4 ≤ b+2048 := by
  intro i
  obtain ⟨hm,hb,hs⟩ := limits mem
  cases q
  · change KVStats.Checked c at ck
    change x < 2 at hx
    change r.group < 4 at hm
    obtain ⟨g',hg,_,_,_,seed,off,_⟩ := ck
    obtain rfl := Option.some.inj (graph.symm.trans hg)
    have hn' : n < 3 := by
      change n < steps x r.alt at hn
      unfold steps at hn; split at hn <;> omega
    have p := KVStats.packetOK (base:=b) (a:=r.alt) (u:=n)
      (off r.alt true r.comp hb) hh ht hb hn' space
    obtain ⟨o,word,each⟩ := p
    obtain ⟨correct,small,fit⟩ := each r.group hm
    have eq : KVStats.address b h i true = addr b h i := by
      simp [KVStats.address,KVStats.stride,addr]; omega
    refine ⟨?_,small,eq ▸ (show KVStats.address b h i true +4 ≤ b+2048 from fit)⟩
    simp only [Access,Bool.false_eq_true,↓reduceIte]
    refine ⟨_,_,_,seed r.alt h hh,word,?_⟩
    have e : KVStats.addPair b (4*(256*h+128)) 0 = KVStats.head b h true := by
      rw [KVStats.add]
      simp [KVStats.head,KVStats.stride]; omega
    rw [e,← eq]
    exact correct
  · change QueryStats.Checked c ∧ QueryStats.Scalar.Addressed c at ck
    obtain ⟨g',hg,formed⟩ := ck.2
    obtain rfl := Option.some.inj (graph.symm.trans hg)
    have small := (QueryStats.lanes (s:=site r) ht).2.2.2.2
    obtain ⟨l,m,u,p,a,loc,fit⟩ := formed h _ t true b hh hs ht small space
    have eq : QueryStats.pos b h i true = addr b h i := by
      simp [QueryStats.pos,QueryStats.pitch,addr]; omega
    rw [← eq]
    exact ⟨⟨l,m,u,p,a,loc⟩,small,fit⟩

theorem visits {logs} (ck : Checked c q) (graph : Sync.graph c = some g)
    (ready : Ready c g (k q)) (done : Complete c g (k q) logs)
    (mem : r ∈ slots q) (hh : h < 2) (ht : t < 256) (hx : x < CausalPath.bound (k q)) :
    (scheduled logs h x t).hist.count (issue q r) = count q r x := by
  obtain ⟨trace,halt⟩ := ready.2 logs done h x t hh hx ht
  cases q
  · change KVStats.Checked c at ck
    obtain ⟨g',hg,_,_,_,_,_,ev⟩ := ck
    obtain rfl := Option.some.inj (graph.symm.trans hg)
    exact histogram mem hx (ev x hx _ _ _ _ trace halt)
  · have e : x = 0 := by change x < 1 at hx; omega
    subst x
    change QueryStats.Checked c ∧ _ at ck
    obtain ⟨g',hg,_,_,each⟩ := ck.1
    obtain rfl := Option.some.inj (graph.symm.trans hg)
    exact ((each (site r) (limits mem).2.2).2.2 (t/64) (by omega) _ _ (CausalK.base trace) halt).2

#print axioms read
#print axioms visits

variable {α : Type} {v : CausalFlow.State α} {o : Ops α} {dw : Array Delta.Inst}
    {M : Nat → α} {f : Flow} {y : Hist}

-- One memory image for the entire launch. A permitted read observes
-- that image after retirement. No reference attention formula, row
-- adaptor or expected arithmetic result occurs in this hypothesis.
def Synced (c : Code) (g : Sync.Graph) (i p : Nat) :=
  ∀ xs ys, Arrive g i (xs ++ p::ys) → VMHistory.Drained c xs

def binds (c : Code) (a : QueueAge.Code) (fs : List Flow) :=
  (Sync.graph c).any fun g => VMHistory.bound c g a && fs.all fun f =>
    f.mul == 0 || (f.deltaPC < a.size && f.sub < a.size &&
      a[f.deltaPC]!.kind == 1 && a[f.sub]!.refs &&& a[f.deltaPC]!.dest != 0)

theorem waited {a} (ok : binds c a fs = true) (safe : QueueAge.Safe a)
    (graph : Sync.graph c = some g) (inFS : f ∈ fs) (on : f.mul ≠ 0) :
    Synced c g f.sub f.deltaPC := by
  simp only [binds,graph,Option.any_some,Bool.and_eq_true,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨_,kind⟩,conflict⟩ := (ok.2 f inFS).resolve_left on
  exact fun _ _ => VMHistory.discharged ok.1 safe kind conflict

def Retires (c : Code) (g : Sync.Graph) (q : Bool) (t h base : Nat)
    (v : CausalFlow.State α) (M : Nat → α) (log : Hist) :=
  ∀ r ∈ slots q, ∀ l p i gap, (i::(gap ++ issue q r::l)) <:+ log →
    VMHistory.Drained c gap →
    Access c g q r t h (l.count (issue q r)) base p →
    v (issue q r::l) (dst q r) 2 = M p

def Folded (c : Code) (g : Sync.Graph) (q : Bool) (r : Slot) (t h x base : Nat)
    (dw : Array Delta.Inst) (o : Ops α) (v : CausalFlow.State α) (M : Nat → α) (f : Flow) (y : Hist) :=
  ∃ p m a u d l, Prior g y f.pack p ∧ Prior g p f.mul m ∧ Origin g f m a ∧
    Prior g m f.sub u ∧ Prior g u f.dpPC d ∧ Prior g u (issue q r) l ∧
    (∃ gap, u = gap ++ issue q r::l ∧ VMHistory.Drained c gap) ∧
    let n := l.count (issue q r)
    let i := index q r t n
    n < count q r x ∧ i < 256 ∧ Wide.Written dw h i ∧
    Access c g q r t h n base (addr base h i) ∧ addr base h i + 4 ≤ base+2048 ∧
    v y f.dst f.half = o.convert (o.mul
      (o.sub (v (f.dpPC::d) f.dp 2) (M (addr base h i))) (probability o v f a))

theorem before {i y z} (p : Prior g y i z) : z <:+ y := by
  obtain ⟨_,u,eq⟩ := p
  exact (List.suffix_cons i z).trans ⟨u,eq.symm⟩

theorem folded (ck : Checked c q) (graph : Sync.graph c = some g)
    (mem : r ∈ slots q) (hh : h < 2) (ht : t < 256) (hx : x < CausalPath.bound (k q))
    (space : b+2048 ≤ 2^64) (wide : Wide.Replayed dw)
    (hits : xs.count (issue q r) = count q r x) (logged : y <:+ xs)
    (wait : Synced c g f.sub f.deltaPC) (ret : Retires c g q t h b v M xs)
    (ok : same c q r f = true) (actual : Result o v g f y) :
    Folded c g q r t h x b dw o v M f y := by
  simp only [same,matchesDP,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨_,nz⟩,load⟩,source⟩,_⟩ := ok
  obtain ⟨p,hp,body⟩ := actual
  simp only [nz,↓reduceIte] at body
  obtain ⟨m,a,u,d,l,hm,origin,hu,hd,hl,value⟩ := body
  rw [load] at hl wait
  obtain ⟨gap,gapEq⟩ := hl.2
  have drained := wait gap l (gapEq ▸ hu.1 : Arrive g f.sub (gap ++ issue q r::l))
  have subpart : (f.sub::(gap ++ issue q r::l)) <:+ xs := by
    rw [← gapEq]
    obtain ⟨z,eq⟩ := hu.2
    exact List.IsSuffix.trans ⟨z,eq.symm⟩ ((before hm).trans ((before hp).trans logged))
  have occ : (issue q r::l) <:+ xs := by
    obtain ⟨u',eq⟩ := hl.2
    exact List.IsSuffix.trans ⟨u',eq.symm⟩
      ((before hu).trans ((before hm).trans ((before hp).trans logged)))
  have n := earlierCount occ
  rw [hits] at n
  obtain ⟨op,small,fit⟩ := read ck graph mem hh ht hx n space
  refine ⟨p,m,a,u,d,l,hp,hm,origin,hu,hd,hl,⟨gap,gapEq,drained⟩,n,small,Wide.writer wide hh small,op,fit,?_⟩
  rw [load,source,ret r mem _ _ _ _ subpart drained op] at value
  exact value

#print axioms folded

-- Prove each accumulator component has a use which actually occurs,
-- even on the shortest valid schedule. All eligible producers for a
-- given port must select the same slot.
def port (p d h : Nat) (f : Flow) :=
  f.pack == p && f.dst == d && f.half == h
def linked (qs : List Chain) (events : List Nat) (f : Flow) :=
  qs.any fun a => a.transposed && a.steps.any fun t =>
    (uses t).contains (f.pack,f.dst) && events.contains t.pc

def covered (c : Code) (q : Bool) (qs : List Chain) (fs : List Flow) :=
  accepts c q fs && (List.range (CausalPath.bound (k q))).all fun x =>
    let ev := CausalK.expected c (k q) x
    (slots q).all fun r =>
      fs.any fun f => same c q r f && f.half < 2 && linked qs ev f &&
        fs.all fun s => !port f.pack f.dst f.half s || same c q r s

variable {qs : List Chain} {bs : List Group}

def Supplied (c : Code) (q : Bool) (qs : List Chain) (fs : List Flow) (dw : Array Delta.Inst) :=
  ∃ g, Sync.graph c = some g ∧ Ready c g (k q) ∧
    ∀ logs, Complete c g (k q) logs →
    ∀ h x t, h < 2 → x < CausalPath.bound (k q) → t < 256 →
    let xs := (scheduled logs h x t).hist
    ∀ r ∈ slots q, ∃ chain ∈ qs, chain.transposed = true ∧ ∃ s ∈ chain.steps,
      s.pc ∈ xs ∧ ∃ f ∈ fs, (f.pack,f.dst) ∈ uses s ∧ same c q r f = true ∧
      ∀ y, (s.pc::y) <:+ xs → ∀ (α : Type) (o : Ops α) (v : CausalFlow.State α) (M : Nat → α) b,
        b+2048 ≤ 2^64 → Sem c g o v → Retires c g q t h b v M xs →
        Folded c g q r t h x b dw o v M f y

theorem supply {ps age} (sync : binds c age fs = true) (safe : QueueAge.Safe age)
    (ok : covered c q qs fs = true) (ck : Checked c q)
    (work : WaveMachine.Certified c (k q) bs)
    (flow : CausalFlow.Certified c qs fs) (wide : Wide.Checked dw ps) :
    Supplied c q qs fs dw := by
  obtain ⟨g,hg,exec⟩ := id work
  obtain ⟨g',hg',delivery⟩ := flow
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  have ready := OutputGrid.ready work hg
  refine ⟨g,hg,ready,?_⟩
  intro logs run h x t hh hx ht xs r mem
  obtain ⟨trace,halt⟩ := ready.2 logs run h x t hh hx ht
  have eventLog : xs.reverse.filter (CausalK.event c) = CausalK.expected c (k q) x :=
    (((exec x hx).1.cert.2.2 _ _ _ _ (by change t / 64 < 4; omega) trace).2.2.2 halt).1
  simp only [covered,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true,
    linked,List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨f,hf,⟨⟨_,small⟩,chain,hc,trans,s,hs,pair,used⟩,all⟩ := ok.2 x hx r mem
  rw [← eventLog,List.mem_filter,List.mem_reverse] at used
  obtain ⟨z,hz,pack,dstEq,half,_,formula⟩ :=
    delivery chain hc trans s hs (f.pack,f.dst) pair f.half (by simp; omega)
  have ports : port f.pack f.dst f.half z = true := by simp [port,pack,dstEq,half]
  have agree : same c q r z = true := by simpa [ports] using all z hz
  refine ⟨chain,hc,trans,s,hs,used.1,z,hz,by rw [pack,dstEq]; exact pair,agree,?_⟩
  intro y seg α o v M b space sem retire
  obtain ⟨newer,e⟩ := seg
  have path := CausalSource.earlier (CausalPath.arrive (CausalK.base trace)) e.symm
  have tail : y <:+ xs := (List.suffix_cons s.pc y).trans ⟨newer,e⟩
  exact folded ck hg mem hh ht hx space wide.1 (visits ck hg ready run mem hh ht hx)
    tail (waited sync safe hg hz (by
      simp only [same,matchesDP,Bool.and_eq_true,bne_iff_ne] at agree
      exact agree.1.1.1.2)) retire agree (formula α o v sem y path)

#print axioms supply

-- The converse quantifies over *all* transposed MMAC uses and both
-- halves, not only the witness picked for each dP slot. dV may take a
-- probability directly. No dQ half is allowed to use that shortcut.
def AllUses (c : Code) (q : Bool) (qs : List Chain) (fs : List Flow) (dw : Array Delta.Inst) :=
  ∃ g, Sync.graph c = some g ∧ Ready c g (k q) ∧
    ∀ logs, Complete c g (k q) logs →
    ∀ h x t, h < 2 → x < CausalPath.bound (k q) → t < 256 →
    let xs := (scheduled logs h x t).hist
    ∀ chain ∈ qs, chain.transposed = true → ∀ s ∈ chain.steps,
    ∀ z ∈ uses s, ∀ half ∈ [0,1], ∃ f ∈ fs, f.pack = z.1 ∧ f.dst = z.2 ∧ f.half = half ∧
      ∀ y, (s.pc::y) <:+ xs → ∀ (α : Type) (o : Ops α) (v : CausalFlow.State α) (M : Nat → α) b,
        b+2048 ≤ 2^64 → Sem c g o v → Retires c g q t h b v M xs →
        (q = false ∧ f.mul = 0 ∧ Result o v g f y) ∨
        (∃ r ∈ slots q, same c q r f = true ∧ Folded c g q r t h x b dw o v M f y)

theorem allUses {ps age} (sync : binds c age fs = true) (safe : QueueAge.Safe age)
    (ok : covered c q qs fs = true) (ck : Checked c q)
    (work : WaveMachine.Certified c (k q) bs)
    (flow : CausalFlow.Certified c qs fs) (wide : Wide.Checked dw ps) :
    AllUses c q qs fs dw := by
  obtain ⟨g,hg,exec⟩ := id work
  obtain ⟨g',hg',delivery⟩ := flow
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  have ready := OutputGrid.ready work hg
  refine ⟨g,hg,ready,?_⟩
  intro logs run h x t hh hx ht xs chain hc trans s hs z hz half portOK
  obtain ⟨f,hf,pack,dstEq,halfEq,_,formula⟩ := delivery chain hc trans s hs z hz half portOK
  refine ⟨f,hf,pack,dstEq,halfEq,?_⟩
  intro y seg α o v M b space sem retire
  obtain ⟨trace,_⟩ := ready.2 logs run h x t hh hx ht
  obtain ⟨newer,e⟩ := seg
  have path := CausalSource.earlier (CausalPath.arrive (CausalK.base trace)) e.symm
  have tail : y <:+ xs := (List.suffix_cons s.pc y).trans ⟨newer,e⟩
  have actual := formula α o v sem y path
  have test := ((Bool.and_eq_true _ _).mp ok).1
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_filter,bne_iff_ne,Bool.or_eq_true,Bool.not_eq_true'] at test
  by_cases active : f.mul = 0
  · exact Or.inl ⟨test.1.1.1.resolve_right (fun h => h f hf active),active,actual⟩
  obtain ⟨r,mem,agree⟩ := test.2 f ⟨hf,active⟩
  exact Or.inr ⟨r,mem,agree,folded ck hg mem hh ht hx space wide.1
    (visits ck hg ready run mem hh ht hx) tail (waited sync safe hg hf active) retire agree actual⟩

#print axioms allUses

-- Edit one real subtraction AND its recovered dataflow record. Both
-- alternatives read a real VM destination. A decoder-only check and
-- an arithmetic-only check should accept the new operation.
def source (q : Bool) := if q then 1212 else 1581
def changed (q : Bool) (f : Flow) :=
  if f.sub == source q then
    {f with delta := if q then 216 else 144, deltaPC := if q then 665 else 1257}
  else f
def edit (c : Code) (q : Bool) :=
  c.setIfInBounds (source q)
    (if q then binary 0x04000000 1 13 216 else binary 0x04000000 133 190 144)

def mutation (c : Code) (q : Bool) (qs : List Chain) (fs : List Flow) :=
  let m := edit c q
  let steps := fs.map (changed q)
  Sync.graph m == Sync.graph c &&
    (fs.any fun f => f.sub == source q && f.delta == (if q then 215 else 143)) &&
    steps.all (CausalFlow.encoded m qs) && !accepts m q steps

def Fault (c : Code) (q : Bool) (qs : List Chain) (fs : List Flow) :=
  let m := edit c q
  let steps := fs.map (changed q)
  Sync.graph m = Sync.graph c ∧
    (∃ f ∈ fs, f.sub = source q ∧ f.delta = (if q then 215 else 143)) ∧
    (∀ f ∈ steps, CausalFlow.encoded m qs f = true) ∧ accepts m q steps = false ∧
    ∀ t, t < 256 →
      let r := index q ⟨false,0,0⟩ t (if q then 0 else 1)
      let wrong := index q ⟨false,if q then 4 else 1,0⟩ t (if q then 0 else 1)
      r + (if q then 64 else 1) = wrong ∧ wrong < 129

theorem fault (ok : mutation c q qs fs = true) : Fault c q qs fs := by
  simp only [mutation,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,
    List.all_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2,?_⟩
  intro t ht r wrong
  have le := (QueryStats.lanes (s:=QueryStats.lower) ht).2.1
  have k := (KVHead.selection ht (j:=0) (by decide)).2.1
  unfold wrong r
  cases q <;> simp [index,site,QueryStats.row,QueryStats.start,KVStats.row,KVStats.tile] <;> omega

#print axioms fault

end Hcu.Attention.DeltaUse
