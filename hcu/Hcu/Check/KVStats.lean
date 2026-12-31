import Hcu.Check.QueryStats

namespace Hcu.Attention.KVStats
set_option maxRecDepth 4096
open Raw KVHead CausalPath

def steps (x : Nat) (a : Bool) := if a then 1+x else 3-x
def dot (a : Bool) := if a then 3159 else 1257
def more (a : Bool) := if a then 3281 else 1379
def pre (a : Bool) := more a+8
def packet (p b : Nat) := p+b+(b == 3).toNat
def packets (p : Nat) := (List.range 4).map (packet p)
def body (a : Bool) (n u : Nat) :=
  [if a then 2984 else 1082] ++ packets (dot a) ++ [more a] ++
    if u+1 < n then [more a+3,more a+4,more a+6,more a+7] ++ packets (pre a) else []
def segment (a : Bool) (n : Nat) :=
  [atLoad a 0] ++ (List.range n).flatMap (body a n)
def expected (x : Nat) := segment false (3-x) ++ segment true (1+x)
def watch (i : Nat) :=
  if i < 794 || i > 3293 then false
  else if i ≤ 918 || (2702 ≤ i && i ≤ 2820) then
    (List.range 16).any fun j => atLoad (decide (2702 ≤ i)) j == i
  else
    let a := decide (i ≥ 2026)
    let q := more a
    i == (if a then 2984 else 1082) || i == q ||
    i == q+3 || i == q+4 || i == q+6 || i == q+7 ||
    (packets (dot a)).contains i || (packets (pre a)).contains i

def events (g : Sync.Graph) (x : Nat) :=
  CausalK.validFor watch g .kv x (CausalK.proposeFor watch g .kv x) (expected x).toArray

theorem ordered {g x w t i xs} (h : events g x = true)
    (tr : CausalK.Trace g .kv x w t i xs) (done : g[i]? = some .halt) :
    xs.reverse.filter watch = expected x := by
  simpa using CausalK.ordered h tr done

#print axioms ordered

open QueryStats.Scalar (State alu run pair64 put)
open CausalGrad (loadSlot saveSlot)
def seeds (h : Nat) : State :=
  {regs := fun i => match i with
    | 8 => some 0
    | 34 => some h
    | 9 | 47 => some 3
    | 45 => some 129
    | 126 | 127 => some (Raw.radix-1)
    | _ => none
   spills := fun _ => none
   spillV := 213}

def start (c : Code) (g : Sync.Graph) (a : Bool) (h : Nat) : Option (Nat × Nat) := do
  let z := seeds h
  let x ← alu (← c[8]?) {z with regs := put z.regs 0 (some 2)}
  let y ← alu (← c[20]?) {x with regs := put x.regs 0 (some 256)}
  let f ← alu (← c[37]?) {y with regs := put y.regs 1 (some 0)}
  let t ← alu (← c[169]?) {z with spills := f.spills}
  let t ← alu (← c[if a then 2030 else 234]?) t
  let t ← alu (← c[if a then 2173 else 202]?) t
  let t ← alu (← c[if a then 2175 else 205]?) t
  let t ← alu (← c[if a then 2324 else 370]?) t
  let t ← if a then run c g 2374 45 2329 t else run c g 422 47 375 t
  return (← pair64 t.regs (if a then 52 else 84),← pair64 t.regs 0)

def operands : List (Nat × Nat) :=
  [(0,two 0xc00a0b02 0xb0),(1,two 0xc0020002 0x60),(2,0xbea20007),
   (8,saveSlot 213 0 0),(12,two 0xc0060002 0xa0),(14,saveSlot 213 2 0),(15,saveSlot 213 3 1),
   (17,two 0xc0020002 0xc4),(20,saveSlot 213 4 0),(35,two 0xc0020042 0x228),
   (37,saveSlot 213 8 1),(50,two 0xc0060082 0x318),(61,saveSlot 213 21 2),(62,saveSlot 213 22 3),
   (169,saveSlot 213 47 45),(234,loadSlot 213 47 93),(370,loadSlot 213 8 5),
   (467,0x8e828254),(469,loadSlot 213 2 6),(471,loadSlot 213 3 7),
   (473,0x805c0206),(474,0x825d0307),(482,loadSlot 213 21 6),(483,loadSlot 213 22 7),
   (487,0x8e808200),(489,0x803a0006),(490,0x82390107),
   (2030,loadSlot 213 47 77),(2324,loadSlot 213 8 5),(2422,0x8e828234),
   (2425,loadSlot 213 2 6),(2427,loadSlot 213 3 7),(2430,0x802c0206),(2432,0x822d0307),
   (2440,loadSlot 213 21 6),(2442,loadSlot 213 22 7),(2445,0x8e808200),
   (2447,0x802a0006),(2448,0x822b0107),
   (984,two 0xd28f0094 0x32682),(1249,0x7e0c0239),(1250,0x320b283a),(1253,0x380d2b06),
   (1380,0x7e66025d),(1381,0x32df285c),(1382,two 0x805cff5c 0xffffff00),
   (1383,0x825dc15d),(1384,0x38e12b33),(1385,two 0x803aff3a 0xffffff00),(1386,0x8239c139),
   (2885,two 0xd28f0093 0x32482),(3151,0x7e0a022b),(3152,0x3209262a),(3155,0x380b2905),
   (3282,0x7e64022d),(3283,0x32dd262c),(3284,two 0x802cff2c 0xffffff00),
   (3285,0x822dc12d),(3286,0x38df2932),(3287,two 0x802aff2a 0xffffff00),(3288,0x822bc12b)]

def deps : List CausalTail.Dep :=
  [(0,169,45),(1,8,0),(12,14,0),(12,15,1),(17,20,0),(35,37,1),(50,61,2),(50,62,3),
   (169,234,559),(169,2030,559),(37,370,520),(37,2324,520),
   (14,469,514),(15,471,515),(61,482,533),(62,483,534),(14,2425,514),(15,2427,515),
   (61,2440,533),(62,2442,534),(234,386,93),(2030,2340,77),
   (205,395,4),(205,419,4),(205,795,4),(2175,2349,4),(2175,2371,4),(2175,2703,4),
   (395,467,84),(397,467,85),(419,487,0),(421,487,1),
   (2349,2422,52),(2351,2422,53),(2371,2445,0),(2373,2445,1),
   (467,473,2),(467,474,3),(469,473,6),(471,474,7),
   (482,489,6),(483,490,7),(487,489,0),(487,490,1),
   (2422,2430,2),(2422,2432,3),(2425,2430,6),(2427,2432,7),
   (2440,2447,6),(2442,2448,7),(2445,2447,0),(2445,2448,1),
   (180,202,9),(2152,2173,47),(202,205,64),(2173,2175,58),
   (8,382,512),(8,400,512),(8,2330,512),(20,401,516),(20,2354,516),
   (2,385,34),(2,404,34),(2,2338,34),(2,2355,34),
   (370,375,5),(2324,2329,5),(984,1250,404),(984,1253,405),
   (984,1381,404),(984,1384,405),(2885,3152,403),(2885,3155,404),
   (2885,3283,403),(2885,3286,404),
   (1352,1361,54),(1352,1361,55),(3175,3273,58),(3175,3273,59),
   (1380,1384,307),(3282,3286,306),(1249,1253,262),(3151,3155,261),
   (425,794,299),(2377,2702,299),(794,984,403),(902,984,404),
   (2702,2885,402),(2810,2885,403),(473,802,92),(474,802,93),(2430,2710,44),(2432,2710,45)]

-- An encoded signed 13-bit GLOBAL displacement, in bytes.
def displacement (c : Code) (a d : Bool) (b : Nat) : Option Int := do
  let p := packet (if d then dot a else pre a) b
  let w ← c[p]?
  let src := if d then 5-a.toNat else 111-a.toNat
  let dst := if d then (if b == 3 then src+1 else (if a then 130 else 143)-4*b)
             else reg a (4*b)
  let off := w%8192
  guard (w == two (0xdc5c8000+off) (src+65536*127+16777216*dst))
  return if off < 4096 then (off : Int) else (off : Int)-8192

def distance (d : Bool) (b : Nat) : Int := 64*(b : Int) - if d then 0 else 256
def offsets (c : Code) := [false,true].all fun a =>
  [false,true].all fun d => (List.range 4).all fun b =>
    displacement c a d b == some (distance d b)

-- Independent low-word add, carry, and high-word add. The scalar
-- pointer delta is encoded as (0xffffff00,0xffffffff).
def addPair (p lo hi : Nat) :=
  let s := p%radix + lo
  s%radix + radix*((p/radix+hi+s/radix)%radix)
def dec (p : Nat) := addPair p 0xffffff00 0xffffffff
def ptr (p : Nat) : Nat → Nat
  | 0 => p
  | n+1 => dec (ptr p n)

theorem down {p} (pos : 256 ≤ p) (fit : p < 2^64) : dec p + 256 = p := by
  simp only [dec,addPair,radix]
  omega

theorem move {p n} (pos : 256*n ≤ p) (fit : p < 2^64) : ptr p n + 256*n = p := by
  induction n with
  | zero => simp [ptr]
  | succ n ih =>
    have e := ih (by omega)
    have k := down (by omega : 256 ≤ ptr p n) (by omega)
    rw [ptr]; omega

theorem add (p u : Nat) : addPair p u 0 = (p+u)%2^64 := by
  simp only [addPair,radix]
  omega

def stride (d : Bool) := if d then 256 else 129
def head (base h : Nat) (d : Bool) := base+4*(stride d*h + 128)
def tile (u : Nat) := 128-64*u
def row (u t b j : Nat) := tile u + low t + 16*b + j
def address (base h r : Nat) (d : Bool) := base+4*(stride d*h+r)

-- Flat modulo-64 address addition. The intermediate vector pair can
-- wrap at the top of memory before adding the negative offset. The
-- final packet must be in bounds. u counts completed iterations.
def Packet (c : Code) (a d : Bool) (base h u t b : Nat) :=
  let p := ptr (head base h d) u
  let v := addPair p (4*low t) 0
  ∃ off, displacement c a d b = some off ∧
    ∀ j, j < 4 →
      let r := row (if d then u else u+1) t b j
      ((v : Int) + off + 4*j)%2^64 = (address base h r d : Int) ∧
      r < stride d ∧ address base h r d + 4 ≤ base+8*stride d

theorem packetOK {c a d base h u t b}
    (op : displacement c a d b = some (distance d b)) (hh : h < 2) (ht : t < 256)
    (hb : b < 4) (hu : (if d then u else u+1) < 3)
    (mem : base+8*stride d ≤ 2^64) : Packet c a d base h u t b := by
  have lowOK := (selection ht (j:=0) (by decide)).2.1
  have le : low t ≤ 12 := by omega
  unfold Packet
  intro p v
  have lo : 256*u ≤ head base h d := by
    unfold head; split at hu <;> omega
  have hi : head base h d < 2^64 := by
    unfold head stride at *
    cases d <;> simp at * <;> omega
  have e : p+256*u = head base h d := move lo hi
  have next : v = (p+4*low t)%2^64 := by
    exact add _ _
  refine ⟨_,op,?_⟩
  intro j hj r
  unfold r row tile address
  cases d <;> simp only [head,stride,distance,Bool.false_eq_true,↓reduceIte] at e hu mem ⊢ <;> omega

#print axioms packetOK

-- A source before the loop must stay live across every possible
-- backedge, including the short path through the final trampoline.
def need (d : CausalTail.Dep) (i : Nat) :=
  if d.1 == 984 then 984 < i && i ≤ 1717
  else if d.1 == 2885 then 2885 < i && i ≤ 3619
  else CausalGrad.need false d i

def valid := CausalTail.Path.valid (CausalGrad.defines false) need (CausalGrad.safe false)

-- The low and high SGPR words are distinct (and reversed for
-- s58:s57). A use can come only from the prologue or that word's
-- most recent decrement, even after an arbitrary number of backedges.
def carries : List CausalTail.Dep :=
  [(473,1381,92),(474,1380,93),(489,1250,58),(490,1249,57),
   (473,1382,92),(474,1383,93),(489,1385,58),(490,1386,57),
   (2430,3283,44),(2432,3282,45),(2447,3152,42),(2448,3151,43),
   (2430,3284,44),(2432,3285,45),(2447,3287,42),(2448,3288,43)]

def defines (d : CausalTail.Dep) (i : Nat) := i == d.1 || i == match d.2.2 with
  | 92 => 1382 | 93 => 1383 | 58 => 1385 | 57 => 1386
  | 44 => 3284 | 45 => 3285 | 42 => 3287 | 43 => 3288 | _ => d.1
def lifetime (d : CausalTail.Dep) (i : Nat) :=
  (d.1 < i && i ≤ (if d.1 < 2000 then 1717 else 3619)) ||
    (2000 ≤ d.1 && 3908 ≤ i && i ≤ 3934)
def recurrent := CausalTail.Path.valid defines lifetime (CausalGrad.safe false)

def edit (c : Code) := c.setIfInBounds 1387 (two 0xdc5c8000 0x337f006f)

def accepts (c : Code) := (Sync.graph c).any fun g =>
  (operands.all fun p => c[p.1]? == some p.2) && offsets c &&
  deps.all (valid c g) && carries.all (recurrent c g) &&
  ([false,true].all fun a => (List.range 2).all fun h =>
    start c g a h == some (129*h+128,256*h+128)) &&
  ((List.range 2).all fun x => events g x) && Sync.graph (edit c) == some g &&
  displacement (edit c) false false 0 == some 0

def Checked (c : Code) :=
  ∃ g, Sync.graph c = some g ∧ (∀ p ∈ operands, c[p.1]? = some p.2) ∧
    (∀ d ∈ deps, CausalTail.Path.Reaching (CausalGrad.defines false) (CausalGrad.safe false) c g d) ∧
    (∀ d ∈ carries, CausalTail.Path.Reaching defines (CausalGrad.safe false) c g d) ∧
    (∀ a h, h < 2 → start c g a h = some (129*h+128,256*h+128)) ∧
    (∀ a d b, b < 4 → displacement c a d b = some (distance d b)) ∧
    ∀ x, x < 2 → ∀ w t i xs, CausalK.Trace g .kv x w t i xs → g[i]? = some .halt →
      xs.reverse.filter watch = expected x

theorem certify {c} (ok : accepts c = true) : Checked c := by
  cases hg : Sync.graph c with
  | none => simp [accepts,hg] at ok
  | some g =>
    simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      beq_iff_eq,offsets] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨ops,off⟩,one⟩,recurs⟩,init⟩,log⟩,_⟩,_⟩ := ok
    have casesB : ∀ a : Bool, a ∈ [false,true] := by intro a; cases a <;> simp
    exact ⟨g,hg,ops,fun d hd => CausalTail.Path.reaching _ _ _ (one d hd),
      fun d hd => CausalTail.Path.reaching _ _ _ (recurs d hd),
      fun a => init a (casesB a),fun a d => off a (casesB a) d (casesB d),
      fun x hx _ _ _ _ => ordered (log x hx)⟩

-- Displacing the load to zero causes row 128 plus the first three
-- rows of the next head to be read instead of rows 64..67.
def Fault (c : Code) :=
  Sync.graph (edit c) = Sync.graph c ∧ accepts (edit c) = false ∧
    displacement c false false 0 = some (-256) ∧ displacement (edit c) false false 0 = some 0 ∧
    ∀ base, base+1032 ≤ 2^64 →
      let p := addPair (head base 0 false) (4*low 0) 0
      let q := addPair (head base 1 false) (4*low 0) 0
      p = base+512 ∧ p-256 = address base 0 64 false ∧ p+16 ≤ base+1032 ∧
      (∀ j, j < 3 → p+4*(1+j) = address base 1 j false) ∧
      q = base+1028 ∧ base+1032 < q+16

theorem fault {c} (ok : accepts c = true) : Fault c := by
  obtain ⟨g,hg,_,_,_,_,off,_⟩ := certify ok
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
  have edited := ok.2
  refine ⟨ok.1.2.trans hg.symm,Bool.eq_false_iff.mpr ?_,off false false 0 (by decide),edited,?_⟩
  · intro yes
    obtain ⟨_,_,_,_,_,_,different,_⟩ := certify yes
    have h := different false false 0 (by decide)
    rw [edited] at h
    contradiction
  intro base space p q
  simp only [p,q,add,show low 0 = 0 from rfl,head,address,stride,Bool.false_eq_true,↓reduceIte]
  refine ⟨by omega, by omega, by omega,fun j hj => by omega,by omega,by omega⟩

#print axioms certify
#print axioms fault

-- r is a query row. It must appear iff it can contribute to the
-- key block. This criterion comes from the output tile, not a count
-- of load instructions in the object file.
def InTile (x : Nat) (a : Bool) (r : Nat) :=
  ∃ u t b j, u < steps x a ∧ t < 256 ∧ b < 4 ∧ j < 4 ∧ row u t b j = r

theorem coverage {x a r} (hx : x < 2) (hr : r < 129) :
    InTile x a r ↔ CausalGrid.origin false a x ≤ r := by
  constructor
  · rintro ⟨u,t,b,j,hu,ht,_,_,rfl⟩
    cases a <;> simp [CausalGrid.origin,steps,row,tile] at * <;> omega
  intro ok
  let t := 16*(r%16/4)
  have ht : t < 256 := by unfold t; omega
  refine ⟨2-r/64,t,r%64/16,r%4,?_,ht,by omega,by omega,?_⟩
  · cases a <;> simp [CausalGrid.origin,steps] at * <;> omega
  rw [row,(selection ht (j:=0) (by decide)).2.1]
  unfold tile t
  omega

theorem first {t b j} (ht : t < 256) (hb : b < 4) (hj : j < 4) :
    live t (4*b+j) = true ↔ row 0 t b j < 129 := by
  obtain ⟨_,lo,active⟩ := selection ht (j:=4*b+j) (by omega)
  rw [active,row,lo]
  simp [tile]
  omega

def Block (c : Code) (o : OutputGrid.Logs) (dw : Array Delta.Inst)
    (h x : Nat) (a : Bool) :=
  (∀ g, Sync.graph c = some g →
    ∃ l m, start c g a h = some (l,m) ∧ ∀ base d, base+8*stride d ≤ 2^64 →
      addPair base (4*(if d then m else l)) 0 = head base h d) ∧
  (∀ r, r < 129 → (InTile x a r ↔ CausalGrid.origin false a x ≤ r)) ∧
  ∀ u t b, u < steps x a → t < 256 → b < 4 →
    (∀ base, base+2048 ≤ 2^64 → Packet c a true base h u t b) ∧
    (CausalK.branch .kv x (u+1) (more a) = some (decide (steps x a ≤ u+1))) ∧
    (∀ base, base+1032 ≤ 2^64 → u+1 < steps x a → Packet c a false base h u t b) ∧
    ∀ j, j < 4 →
      let r := row u t b j
      Wide.Written dw h r ∧
      (u = 0 → (live t (4*b+j) = true ↔ r < 129)) ∧
      (0 < u → r < 129) ∧
      (r < 129 → QueryStats.Source o h r)

def Linked (f c : Code) (dw : Array Delta.Inst) :=
  ∃ gf g, Sync.graph f = some gf ∧ Sync.graph c = some g ∧
    OutputGrid.Ready f gf .out ∧ OutputGrid.Ready c g .kv ∧
    ∀ o k, OutputGrid.Complete f gf .out o → OutputGrid.Complete c g .kv k →
    ∀ h x, h < 2 → x < 2 →
      (∀ t, t < 256 → (OutputGrid.scheduled k h x t).hist.reverse.filter watch = expected x) ∧
      ∀ a, Block c o dw h x a

theorem link {f c l bs dw ps} (ck : Checked c) (stat : CausalStatistic.Contract f l)
    (work : WaveMachine.Certified c .kv bs) (wide : Wide.Checked dw ps) : Linked f c dw := by
  obtain ⟨g,hg,_,_,_,seed,access,each⟩ := ck
  obtain ⟨gf,hgf,front,_⟩ := id stat
  have back := OutputGrid.ready work hg
  refine ⟨gf,g,hgf,hg,front,back,?_⟩
  intro o k outRun kvRun h x hh hx
  constructor
  · intro t ht
    obtain ⟨trace,done⟩ := back.2 k kvRun h x t hh hx ht
    exact each x hx _ _ _ _ trace done
  intro a
  refine ⟨?_,fun _ hr => coverage hx hr,?_⟩
  · intro g' eq
    obtain rfl := Option.some.inj (hg.symm.trans eq)
    refine ⟨_,_,seed a h hh,?_⟩
    intro base d mem
    rw [add]
    cases d <;> simp only [head,stride,Bool.false_eq_true,↓reduceIte] at mem ⊢ <;> omega
  intro u t b hu ht hb
  have max : steps x a ≤ 3 := by unfold steps; split <;> omega
  refine ⟨fun _ mem => packetOK (access a true b hb) hh ht hb (by simpa using (show u < 3 by omega)) mem,
    by cases a <;> rfl,fun _ mem more => packetOK (access a false b hb) hh ht hb
      (by simpa using (show u+1 < 3 by omega)) mem,?_⟩
  intro j hj r
  have le : low t ≤ 12 := by rw [(selection ht (j:=0) (by decide)).2.1]; omega
  refine ⟨Wide.writer wide.1 hh (by unfold r row tile; omega),?_,?_,
    fun valid => QueryStats.fromStore stat hgf outRun hh valid⟩
  · intro eq; subst u; exact first ht hb hj
  · unfold r row tile; omega

#print axioms coverage
#print axioms link

end Hcu.Attention.KVStats
