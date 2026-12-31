import Hcu.Check.CausalStatistic
import Hcu.Check.Wide

namespace Hcu.Attention.QueryStats
open Raw WidePack CausalPath

-- One half-tile, shared by an LSE load and an unmasked dot load.
structure Site where
  alt : Bool
  second : Bool
  deriving DecidableEq, Repr

def sites := [Site.mk false false,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
def atPC (a : Bool) := if a then 2523 else 632
def load (s : Site) := atPC s.alt + if s.second then 19 else 6
def dot (s : Site) := atPC s.alt + 32 + s.second.toNat
def enabled (s : Site) (w : Nat) := statOpen w s.alt s.second
def start (s : Site) := 128*s.alt.toNat+64*s.second.toNat
def row (s : Site) (t : Nat) := start s + CausalTail.row t

-- A local rank changes only when an actual read is issued. The
-- disabled case excludes the two instructions bypassed by EXECZ.
def admissible (s : Site) (w i : Nat) :=
  ordinary .dq i && (enabled s w || i+1 < load s || load s < i)
def count (s : Site) (w i : Nat) := (enabled s w && load s < i).toNat
def allCount (s : Site) (i : Nat) := (decide (dot s < i)).toNat

def carries (s : Site) (w i j : Nat) :=
  !permitted .dq 0 w i j ||
    (admissible s w j && count s w i + (i == load s).toNat == count s w j &&
     allCount s i + (i == dot s).toNat == allCount s j)

def localOK (s : Site) (w i : Nat) (n : Sync.Node) :=
  !admissible s w i || match n with
  | .halt => count s w i == (enabled s w).toNat && allCount s i == 1
  | _ => Exec.Targets (carries s w i) n

def visits (g : Sync.Graph) (s : Site) (w : Nat) :=
  (List.range g.size).all fun i => localOK s w i g[i]!

variable {c : Code} {g : Sync.Graph} {s : Site} {w i j t h : Nat} {xs : List Nat}

theorem rule (ck : visits g s w = true) {n} (atI : g[i]? = some n) (src : admissible s w i = true) :
    (match n with
    | .halt => count s w i == (enabled s w).toNat && allCount s i == 1
    | _ => Exec.Targets (carries s w i) n) = true := by
  obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp atI
  have one := List.all_eq_true.mp ck i (List.mem_range.mpr lt)
  rw [getElem!_pos g i lt,eq] at one
  cases n <;> simpa only [localOK,src,Bool.not_true,Bool.false_or] using one

theorem counted (ck : visits g s w = true) (tr : Walk g .dq 0 w i xs) :
    admissible s w i = true ∧ xs.count (load s) = count s w i ∧ xs.count (dot s) = allCount s i := by
  induction tr with
  | start =>
    rcases s with ⟨(_|_),(_|_)⟩ <;> simp [admissible,ordinary,count,allCount,load,atPC,dot]
  | @next i j n xs prior node edge yes ih =>
    have good := rule ck node ih.1
    have next : carries s w i j = true := by
      cases n with
      | halt => contradiction
      | barrier k =>
        change j = k at edge
        subst j
        exact good
      | edge k m =>
        change j = k ∨ j = m at edge
        rcases edge with rfl | rfl
        · exact ((Bool.and_eq_true _ _).mp good).1
        · exact ((Bool.and_eq_true _ _).mp good).2
    simp only [carries,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at next
    rw [List.count_cons,List.count_cons,ih.2.1,ih.2.2]
    exact ⟨next.1.1,by simpa [Bool.toNat] using next.1.2,by simpa [Bool.toNat] using next.2⟩

theorem complete (ck : visits g s w = true) (tr : Walk g .dq 0 w i xs) (done : g[i]? = some .halt) :
    xs.count (load s) = (enabled s w).toNat ∧ xs.count (dot s) = 1 := by
  obtain ⟨src,l,d⟩ := counted ck tr
  have ok := rule ck done src
  rw [l,d]
  simpa using ok

-- Logical lane within each half. The EXECZ result is a wave decision
-- and may differ from the predicate on a particular lane.
theorem lanes (ht : t < 256) :
    WaveMachine.qIndex t = CausalTail.row t ∧ CausalTail.row t < 64 ∧
    (WaveMachine.qLive t s.alt s.second = true ↔ row s t < 129) ∧
    (row s t < 129 → enabled s (t/64) = true) ∧ row s t < 256 := by
  have e : WaveMachine.qIndex t = CausalTail.row t ∧
      (WaveMachine.qIndex t ||| 64) = 64 + CausalTail.row t := by
    suffices ∀ r : Fin 256, WaveMachine.qIndex r = CausalTail.row r ∧
        (WaveMachine.qIndex r ||| 64) = 64 + CausalTail.row r from this ⟨t,ht⟩
    decide +kernel
  refine ⟨e.1,by unfold CausalTail.row; omega,?_⟩
  have b := e.2
  rw [e.1] at b
  have low : CausalTail.row t < 64 := by unfold CausalTail.row; omega
  have hi : 16*(t/64) ≤ CausalTail.row t := by unfold CausalTail.row; omega
  rcases s with ⟨(_|_),(_|_)⟩ <;>
    simp [WaveMachine.qLive,e.1,b,row,start,enabled,statOpen] <;> omega

def firstRow (s : Site) (h : Nat) (isDot : Bool) :=
  (if isDot then 256 else 129)*h + 128*s.alt.toNat
def delta (s : Site) := 256*s.second.toNat
def scalarReg (a : Bool) := if a then 4 else 10
def dst (s : Site) (isDot : Bool) := (if isDot then 215 else 4)+s.second.toNat

-- Recover GLOBAL_LOAD_DWORD's scalar or vector base form. Reject
-- other widths and modifiers; extract the actual displacement.
def request (c : Code) (s : Site) (isDot : Bool) : Option Nat := do
  let pc := if isDot then dot s else load s
  let op ← c[pc]?
  let addr := if isDot then 6 else if s.second then 5 else 3
  let base := if isDot then 127 else scalarReg s.alt
  let off := op%4096
  guard (op == two (0xdc508000+off) (addr+65536*base+16777216*dst s isDot))
  return off

def same (c : Code) (s : Site) :=
  request c s false == some (delta s) && request c s true == some (delta s)

def deps : List CausalTail.Dep :=
  [(9,11,0),(9,12,1),(42,44,2),(42,45,3),
   (11,443,513),(12,444,514),(44,450,523),(45,452,524),
   (11,2364,513),(12,2365,514),(44,2360,523),(45,2367,524),
   (443,446,12),(444,447,13),(445,446,10),(445,447,11),
   (450,455,12),(452,457,13),(453,455,6),(453,457,7),
   (2364,2369,6),(2365,2370,7),(2366,2369,4),(2366,2370,5),
   (2360,2376,10),(2367,2377,11),(2374,2376,6),(2374,2377,7),
   (400,632,467),(404,632,469),(529,634,1),(529,641,1),
   (2319,2523,467),(2323,2523,469),(2419,2525,12),(2419,2532,12),
   (446,638,10),(447,638,11),(446,651,10),(447,651,11),(455,659,6),(457,654,7),
   (2369,2529,4),(2370,2529,5),(2369,2542,4),(2370,2542,5),
   (2376,2550,10),(2377,2545,11),(632,637,258),(632,640,258),(632,650,258),
   (632,653,258),(642,653,259),(653,659,262),(653,660,263),(654,660,259),
   (659,664,262),(660,664,263),(659,665,262),(660,665,263),
   (2523,2528,258),(2523,2531,258),(2523,2541,258),(2523,2544,258),
   (2533,2544,259),(2544,2550,262),(2544,2551,263),(2545,2551,259),
   (2550,2555,262),(2551,2555,263),(2550,2556,262),(2551,2556,263)]

open CausalGrad (loadSlot saveSlot)
def scalarOps : List (Nat × Nat) :=
  [(9,two 0xc0060002 0xa0),(10,0xbf8cc07f),(11,saveSlot 238 1 0),(12,saveSlot 238 2 1),
   (42,two 0xc0060082 0x318),(43,0xbf8cc07f),(44,saveSlot 238 11 2),(45,saveSlot 238 12 3),
   (400,0x21a60082),(404,0x27aa008f),(529,CausalGrad.minus 1 81 0),
   (2319,0x21a60082),(2323,0x27aa008f),(2419,CausalGrad.minus 12 95 52),
   (443,loadSlot 238 1 12),(444,loadSlot 238 2 13),(445,0x8e8a8256),
   (446,0x800a0a0c),(447,0x820b0b0d),
   (450,loadSlot 238 11 12),(452,loadSlot 238 12 13),(453,0x8e868206),
   (455,0x8006060c),(456,0x7e0a0308),(457,0x8207070d),
   (2360,loadSlot 238 11 10),(2364,loadSlot 238 1 6),(2365,loadSlot 238 2 7),
   (2366,0x8e848228),(2367,loadSlot 238 12 11),(2369,0x80040406),(2370,0x82050507),
   (2374,0x8e868222),(2376,0x800a060a),(2377,0x820b070b)]

def control (a : Bool) : List (Nat × Nat) :=
  let tmp := if a then 6 else 4
  let lim := if a then 12 else 1
  let pair := if a then 10 else 6
  let save := 0xbe80206a + tmp*65536
  let restore := 0x87fe007e + tmp*256
  [(0,two 0xd2010002 0x75561d3),(1,two 0x7e0802ff 0x7f800000),
   (2,0x7d880400+lim),(3,save),(4,0xbf880003),(5,0x24060482),(7,restore),
   (8,0x280604c0),(9,0x7d860600+lim),(10,0x7e060280),(11,save),
   (12,0x8880007e+65792*tmp),(13,two (0xbe8000ff+65536*lim) 0x7f800000),
   (14,0xbe802100+65537*tmp),(15,0x7e0a0200+lim),(16,0x88fe007e+256*tmp),
   (17,0xbf880003),(18,0x240a0482),(20,restore),(21,two 0xd28f0006 0x20482),
   (22,0x7e060201+pair),(27,0x320c0c00+pair),(28,0x380e0f03)]

def instructions (c : Code) :=
  (scalarOps.all fun p => c[p.1]? == some p.2) &&
  [false,true].all fun a => (control a).all fun p => c[atPC a+p.1]? == some p.2

-- Env 0/1 are the two spill halves of the pointer, 2/3 are
-- the selected row offset (in elements) before the scalar shift.
-- Do not collapse the physical two-add-with-carry sequence to a
-- natural addition until both instructions and no wrap are checked.
open Address
def setup (e : Env) (s : Site) (h base : Nat) (d : Bool) :=
  Holds e (pair 0) base ∧ Small e (pair 2) (firstRow s h d)
def displaced (t off : Nat) :=
  let head := plus (pair 0) (twice (twice (pair 2)))
  let vector := twice (twice (.lit (WaveMachine.qIndex t),.lit 0))
  plus (plus head vector) (.lit off,.lit 0)
def pointer (c : Code) (s : Site) (d : Bool) (t : Nat) :=
  (request c s d).map (displaced t)
def pitch (d : Bool) := if d then 256 else 129
def pos (base h r : Nat) (d : Bool) := base + 4*(pitch d*h + r)

theorem mul4 {e : Env} {v : Pair} {x : Nat} (lo : Small e v x) (hi : x < 512) :
    Small e (twice (twice v)) (4*x) := by
  simp only [Small,twice,Address.eval,lo.1,lo.2,radix]
  constructor <;> omega

theorem locate {e base off} {d : Bool} (abi : setup e s h base d)
    (hh : h < 2) (ht : t < 256) (ho : off < 4096)
    (space : base + 4*firstRow s h d + 4*CausalTail.row t + off < 2^64) :
    Holds e (displaced t off) (base + 4*firstRow s h d + 4*CausalTail.row t + off) := by
  have pre : firstRow s h d < 512 := by
    unfold firstRow
    have := Bool.toNat_le s.alt
    split <;> omega
  have rowOK := (lanes (s:=s) ht)
  have vec : Small e (.lit (WaveMachine.qIndex t),.lit 0) (CausalTail.row t) :=
    ⟨rowOK.1,rfl⟩
  have a := addSmall abi.1 (mul4 abi.2 pre) (by omega)
  have b := addSmall a (mul4 vec (by have := rowOK.2.1; omega)) (by omega)
  exact addSmall b ⟨rfl,rfl⟩ space

theorem offsetOK (s : Site) (h t base : Nat) (d : Bool) :
    base + 4*firstRow s h d + 4*CausalTail.row t + delta s =
      pos base h (row s t) d := by
  unfold firstRow row start delta pos pitch
  omega

theorem address {d : Bool} {e base} (ok : request c s d = some (delta s))
    (abi : setup e s h base d) (hh : h < 2) (ht : t < 256)
    (hr : row s t < pitch d) (mem : base + 8*pitch d ≤ 2^64) :
    ∃ u, pointer c s d t = some u ∧ Holds e u (pos base h (row s t) d) ∧
      pos base h (row s t) d + 4 ≤ base + 8*pitch d := by
  have fits : pos base h (row s t) d + 4 ≤ base + 8*pitch d := by
    cases d <;> simp only [pos,pitch,Bool.false_eq_true,↓reduceIte] at * <;> omega
  refine ⟨displaced t (delta s),by rw [pointer,ok];rfl,?_,fits⟩
  rw [← offsetOK]
  exact locate abi hh ht (by unfold delta; have := Bool.toNat_le s.second; omega)
    (by rw [offsetOK]; omega)

-- Dropping the 256-byte immediate changes only the second LSE
-- address. It still names a valid first-half element of the same head.
def upper : Site := ⟨false,true⟩
def lower : Site := ⟨false,false⟩
def edit (c : Code) := c.setIfInBounds 651 (two 0xdc508000 0x50a0005)
def accepts (c : Code) :=
  instructions c && sites.all (same c) &&
  (Sync.graph c).any fun g => (deps.all (CausalGrad.valid true c g)) &&
    (sites.all fun s => (List.range 4).all fun w => visits g s w) &&
    (Sync.graph (edit c) == some g) && instructions (edit c) &&
    request (edit c) upper false == some 0

def Mistake (c : Code) :=
  Sync.graph (edit c) = Sync.graph c ∧ instructions (edit c) = true ∧
    accepts (edit c) = false ∧ ∀ (base h t : Nat), h < 2 → t < 256 → base+1032 ≤ 2^64 →
    let wanted := row upper t
    let actual := row lower t
    actual + 64 = wanted ∧ wanted < 129 ∧
    WaveMachine.qLive t false true = true ∧
    ∀ e, setup e upper h base false →
      ∃ a b, pointer c upper false t = some a ∧ pointer (edit c) upper false t = some b ∧
        Holds e a (pos base h wanted false) ∧ Holds e b (pos base h actual false) ∧
        pos base h actual false + 256 = pos base h wanted false ∧
        pos base h wanted false + 4 ≤ base+1032

theorem mistake (ok : accepts c = true) : Mistake c := by
  cases hg : Sync.graph c with
  | none => simp [accepts,hg] at ok
  | some g =>
    simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨_,original⟩,⟨⟨⟨⟨_,_⟩,graph⟩,controlOK⟩,changed⟩⟩ := ok
    have fail : accepts (edit c) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have all := (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp yes).1)).2
      have agree := List.all_eq_true.mp all upper (by decide)
      unfold same at agree
      rw [changed] at agree
      simp [delta,upper] at agree
    refine ⟨graph.trans hg.symm,controlOK,fail,?_⟩
    intro base h t hh ht space wanted actual
    have r := (lanes (s:=upper) ht).2.1
    have exact : actual + 64 = wanted := by unfold actual wanted row start lower upper; simp; omega
    have active : wanted < 129 := by unfold wanted row start upper; simp; omega
    refine ⟨exact,active,(lanes (s:=upper) ht).2.2.1.mpr active,?_⟩
    intro e abi
    have yes := (Bool.and_eq_true _ _ |>.mp (original upper (by decide))).1
    obtain ⟨a,pa,ha,out⟩ := address (beq_iff_eq.mp yes) abi hh ht active space
    have diff : pos base h actual false + 256 = pos base h wanted false := by
      unfold pos; omega
    refine ⟨a,displaced t 0,pa,by rw [pointer,changed];rfl,ha,?_,diff,out⟩
    rw [show actual = row lower t from rfl,← offsetOK]
    apply locate (s:=lower) abi hh ht (by decide)
    change base + 4*firstRow lower h false + 4*CausalTail.row t + delta lower < 2^64
    rw [offsetOK]
    change pos base h actual false < 2^64
    change pos base h wanted false + 4 ≤ base + 1032 at out
    omega

def segment (r : Nat) : Site := ⟨decide (128 ≤ r),decide (64 ≤ r%128)⟩
def owner (r lane : Nat) := 64*(r%64/16)+16*lane+r%16

theorem covers {r lane} (hr : r < 256) (hl : lane < 4) :
    segment r ∈ sites ∧ owner r lane < 256 ∧ row (segment r) (owner r lane) = r ∧
    owner r lane % 64 / 16 = lane := by
  have site : ∀ s : Site, s ∈ sites := by
    rintro ⟨(_|_),(_|_)⟩ <;> decide
  refine ⟨site _,?_,?_,?_⟩
  · unfold owner; omega
  · suffices ∀ i : Fin 256, ∀ j : Fin 4, row (segment i) (owner i j) = i.val from this ⟨_,hr⟩ ⟨_,hl⟩
    decide +kernel
  · unfold owner; omega

theorem inverse (s : Site) (ht : t < 256) :
    segment (row s t) = s ∧ owner (row s t) (t%64/16) = t := by
  suffices ∀ i : Fin 256, segment (row s i) = s ∧ owner (row s i) (i.val%64/16) = i.val from this ⟨_,ht⟩
  rcases s with ⟨(_|_),(_|_)⟩ <;> decide +kernel

def Checked (c : Code) :=
  ∃ g, Sync.graph c = some g ∧ instructions c = true ∧
    (∀ d ∈ deps, CausalTail.Path.Reaching (CausalGrad.defines true) (CausalGrad.safe true) c g d) ∧
    ∀ s ∈ sites, request c s false = some (delta s) ∧ request c s true = some (delta s) ∧
      ∀ w, w < 4 → ∀ i xs, Walk g .dq 0 w i xs → g[i]? = some .halt →
        xs.count (load s) = (enabled s w).toNat ∧ xs.count (dot s) = 1

theorem certify (ok : accepts c = true) : Checked c := by
  cases hg : Sync.graph c with
  | none => simp [accepts,hg] at ok
  | some g =>
    simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      beq_iff_eq,same] at ok
    obtain ⟨⟨inst,all⟩,⟨⟨⟨⟨links,valid⟩,_⟩,_⟩,_⟩⟩ := ok
    refine ⟨g,hg,inst,fun d mem => CausalTail.Path.reaching _ _ _ (links d mem),?_⟩
    intro s hs
    exact ⟨(all s hs).1,(all s hs).2,fun w hw _ _ => complete (valid s hs w hw)⟩

#print axioms certify
#print axioms mistake

-- Only completed launches are compared here. Ready supplies witnesses
-- for both grids, and the result holds for *every* such pair of logs.
open OutputGrid (Ready Complete Logs scheduled)
open CausalStatistic (target image)
def Access (c : Code) (s : Site) (t h : Nat) (d : Bool) (p : Nat → Nat) :=
  ∀ base e, base + 8*pitch d ≤ 2^64 → setup e s h base d →
    ∃ u, pointer c s d t = some u ∧ Holds e u (p base) ∧ p base + 4 ≤ base + 8*pitch d

def Source (logs : Logs) (h r : Nat) :=
  let x := CausalStatistic.block r
  let t := CausalStatistic.owner r
  ∃ pre, FinalCell.latest (· = 1635) (scheduled logs h x t).hist = some (1635,pre) ∧
    ∀ v base, image logs v base (target base h r) = some (v h x (t/64) (t%64) pre 72 2)

theorem fromStore {f l} (stat : CausalStatistic.Contract f l) (gf : Sync.graph f = some g)
    {logs} (run : Complete f g .out logs) {r} (hh : h < 2) (hr : r < 129) :
    Source logs h r := by
  obtain ⟨g',hg',_,_,_,_,_,_,_,_,each⟩ := stat
  obtain rfl := Option.some.inj (gf.symm.trans hg')
  obtain ⟨_,_,_,_,_,pre,_,latest,_⟩ := each logs run 0 h r hh hr (by decide)
  exact ⟨pre,latest,fun v _ => CausalStatistic.lookup hh hr latest v⟩

def Linked (f c : Code) (dw : Array Delta.Inst) :=
  ∃ gf g, Sync.graph f = some gf ∧ Sync.graph c = some g ∧ Ready f gf .out ∧ Ready c g .dq ∧
    ∀ o q, Complete f gf .out o → Complete c g .dq q →
    ∀ h s t, h < 2 → s ∈ sites → t < 256 →
      let xs := (scheduled q h 0 t).hist
      let r := row s t
      xs.count (dot s) = 1 ∧ Wide.Written dw h r ∧
      Access c s t h true (fun base => base+(1024*h+4*r)) ∧
      xs.count (load s) = (enabled s (t/64)).toNat ∧
      (WaveMachine.qLive t s.alt s.second = true ↔ r < 129) ∧
      (r < 129 → xs.count (load s) = 1 ∧ Access c s t h false (fun base => target base h r) ∧
        Source o h r)

theorem link {f l bs dw ps} (ck : Checked c) (stat : CausalStatistic.Contract f l)
    (work : WaveMachine.Certified c .dq bs) (wide : Wide.Checked dw ps) : Linked f c dw := by
  obtain ⟨g,hg,_,_,each⟩ := ck
  obtain ⟨gf,hgf,front,_⟩ := id stat
  have back := OutputGrid.ready work hg
  refine ⟨gf,g,hgf,hg,front,back,?_⟩
  intro o q outRun dqRun h s t hh hs ht xs r
  obtain ⟨trace,done⟩ := back.2 q dqRun h 0 t hh (by decide) ht
  obtain ⟨lse,dotOK,finished⟩ := each s hs
  obtain ⟨hits,once⟩ := finished (t/64) (by omega) _ _ (CausalK.base trace) done
  obtain ⟨_,_,live,issued,small⟩ := lanes (s:=s) ht
  refine ⟨once,Wide.writer wide.1 hh small,?_,hits,live,?_⟩
  · intro base e mem abi
    dsimp only
    rw [show base+(1024*h+4*r) = pos base h r true by unfold pos pitch; simp; omega]
    exact address dotOK abi hh ht small mem
  intro valid
  refine ⟨hits.trans (by rw [issued valid]; rfl),?_,fromStore stat hgf outRun hh valid⟩
  intro base e mem abi
  exact address lse abi hh ht valid mem

#print axioms link

namespace Scalar
open CausalTail (Dep)
def moreDeps : List CausalTail.Dep :=
  [(143,215,6),(1,7,0),(14,17,0),(29,348,78),(29,349,78),(349,1869,550),
   (1869,2270,78),(215,1875,544),(1875,1976,6),(1977,2081,4),
   (143,370,0),(143,394,0),(143,529,0),(2081,2291,52),(2081,2313,52),(2081,2419,52),
   (0,361,57),(0,1971,57),(0,2282,57),(3,360,82),(3,379,82),(3,2280,82),(3,2297,82),
   (7,357,512),(7,375,512),(7,2271,512),(17,376,515),(17,2296,515),
   (370,445,86),(372,445,87),(394,453,6),(396,453,7),
   (2291,2366,40),(2293,2366,41),(2313,2374,34),(2315,2374,35)]

def must (d : Dep) (i : Nat) := d.1 < i && i ≤ d.2.1
def gap (c : Code) (d : Dep) (i j : Nat) :=
  !CausalPath.nonempty .dq i j || !must d j || i == d.1 ||
    (must d i && CausalGrad.safe true c i d.2.2)
def path (c : Code) (g : Sync.Graph) (d : Dep) :=
  must d d.2.1 && (List.range g.size).all fun i => Exec.Targets (gap c d i) g[i]!

def Reaches (c : Code) (g : Sync.Graph) (d : Dep) :=
  ∀ w xs, Walk g .dq 0 w d.2.1 xs →
    ∃ l r, xs = l ++ d.1::r ∧ ∀ i ∈ l, CausalGrad.safe true c i d.2.2 = true

theorem reaches {d} (h : path c g d = true) : Reaches c g d := by
  simp only [path,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  suffices aux : ∀ w j xs, Walk g .dq 0 w j xs → must d j = true →
      ∃ l r, xs = l ++ d.1::r ∧ ∀ i ∈ l, CausalGrad.safe true c i d.2.2 = true from
      fun w xs p => aux w _ xs p h.1
  intro w j xs walk
  induction walk with
  | start => simp [must]
  | @next i j n xs prior node edge ok ih =>
    intro hj
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have good := h.2 i lt
    rw [getElem!_pos g i lt,eq] at good
    have step : gap c d i j = true := by
      cases n with
      | halt => contradiction
      | barrier k => change j = k at edge; subst j; exact good
      | edge a b =>
        change j = a ∨ j = b at edge
        simp only [Exec.Targets,Bool.and_eq_true] at good
        rcases edge with rfl|rfl
        · exact good.1
        · exact good.2
    have yes := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1
    simp [gap,hj,yes] at step
    rcases step with eq | ⟨needI,safe⟩
    · subst i; exact ⟨[],xs,rfl,by simp⟩
    obtain ⟨l,r,e,m⟩ := ih needI
    refine ⟨i::l,r,by simp [e],?_⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl|x
    · exact safe
    · exact m _ x


-- Evaluate scalar address formation, including the mirrored block
-- index. Unknown SGPRs poison their consumers. In particular an
-- unknown branch condition cannot be resolved by guessing a path.
abbrev Bank := Nat → Option Nat
structure State where
  regs : Bank
  spills : Bank
  flag : Option Bool := none
  spillV : Nat := 238

def put (b : Bank) (i : Nat) (v : Option Nat) : Bank :=
  fun j => if i == j then v else b j
def read (b : Bank) (a : Nat) : Option Nat := do
  if a < 128 then return ← b a
  if a < 193 then return a-128
  if a < 209 then return Raw.radix-(a-192)
  none
def pair64 (b : Bank) (a : Nat) : Option Nat := do
  if a < 127 then return (← b a) + Raw.radix*(← b (a+1))
  if a == 193 then return 2^64-1
  if a == 128 then return 0
  none
def put64 (b : Bank) (d : Nat) (v : Option Nat) : Bank :=
  put (put b d (v.map (· % Raw.radix))) (d+1) (v.map (· / Raw.radix))
def mix (v u : Option Nat) (op : Nat → Nat → Nat) := do
  return op (← v) (← u) % Raw.radix
def positive (v : Option Nat) := v.map (· != 0)

def alu (op : Nat) (z : State) : Option State := do
  let w := op%Raw.radix
  let y := op/Raw.radix-1
  let k := w/2^23
  let a := w%256
  let b := w/256%256
  let d := w/65536%128
  let r := z.regs
  let small := op < Raw.radix
  if w/256 == 0xd28a00 && !small then
    guard (a == z.spillV && y/512 ≥ 128 && y/512 < 192 && y%512 < 106)
    return {z with spills := put z.spills (y/512-128) (r (y%512))}
  if w/128 == 0xd2890000/128 && !small then
    guard (y%512 == 256+z.spillV && y/512 ≥ 128 && y/512 < 192)
    return {z with regs := put r a (z.spills (y/512-128))}
  if w/65536 == 0xbf0d && small then
    let flag := do return (((← read r a) >>> ((← read r b)%32)) &&& 1) == 1
    return {z with flag}
  if k == 0xbe800000/2^23 && b == 1 && small then
    return {z with regs := put64 r d (pair64 r a)}
  if k == 0xbe800000/2^23 && b == 4 && small then
    let x := (read r a).map (fun v => Raw.radix-1-v)
    return {z with regs := put r d x, flag := positive x}
  if k == 0x85800000/2^23 && small then
    let v := do if ← z.flag then pair64 r a else pair64 r b
    return {z with regs := put64 r d v}
  if (k == 0x86800000/2^23 || k == 0x88800000/2^23 || k == 0x8e800000/2^23) && small then
    let v : Option Nat := do
      let x ← pair64 r a
      if k == 0x8e800000/2^23 then return (x <<< ((← read r b)%64))%2^64
      let y ← pair64 r b
      return if k == 0x86800000/2^23 then x &&& y else x ^^^ y
    return {z with regs := put64 r d v, flag := positive v}
  guard ((small && b != 255) || (!small && b == 255 && y < Raw.radix))
  let u := read r a
  let v := if b == 255 then some y else read r b
  if k == 0x92000000/2^23 then
    return {z with regs := put r d (mix u v (· * ·))}
  if k == 0x81800000/2^23 then
    return {z with regs := put r d (mix u v fun p q => p+Raw.radix-q), flag := none}
  if k == 0x81000000/2^23 then
    -- Overflow flag is dead for these additions. Do not propagate it.
    return {z with regs := put r d (mix u v (· + ·)), flag := none}
  let x ← if k == 0x8e000000/2^23 then some (mix u v fun p q => p <<< (q%32))
    else if k == 0x8f000000/2^23 then some (mix u v fun p q => p >>> (q%32))
    else if k == 0x90000000/2^23 then some (mix u v fun p q =>
      (if p < 2^31 then p else p + (2^64-2^32)) >>> (q%32))
    else none
  return {z with regs := put r d x, flag := positive x}

def step (c : Code) (g : Sync.Graph) (i : Nat) (z : State) : Option (Nat × State) := do
  let w ← c[i]?
  let some (.edge j k) := g[i]? | none
  if w/65536 == 0xbf84 then return (if ← z.flag then j else k,z)
  if w/65536 == 0xbf86 then return (if (← pair64 z.regs 106) == 0 then k else j,z)
  guard (j == i+1 && k == j)
  return (j,← alu w z)

def run (c : Code) (g : Sync.Graph) (stop : Nat) : Nat → Nat → State → Option State
  | 0,i,z => if i == stop then some z else none
  | fuel+1,i,z => do
    if i == stop then return z
    guard (i < stop)
    let (j,v) ← step c g i z
    guard (i < j)
    run c g stop fuel j v

def entry (h flag : Nat) : State :=
  {regs := fun i => match i with
    | 6 | 8 => some 0
    | 57 => some 129
    | 78 => some flag
    | 82 => some h
    | 126 | 127 => some (Raw.radix-1)
    | _ => none
   spills := fun _ => none}

def slice (c : Code) (g : Sync.Graph) (h : Nat) (alt : Bool)
    (flag pitch : Nat) : Option State := do
  let e := entry h flag
  let a ← alu (← c[7]?) {e with regs := put e.regs 0 (some 2)}
  let b ← alu (← c[17]?) {a with regs := put a.regs 0 (some pitch)}
  let z := {e with spills := b.spills}
  if alt then
    let z ← alu (← c[215]?) z
    let z ← alu (← c[349]?) z
    let z ← alu (← c[1869]?) z
    let z ← alu (← c[1875]?) z
    let z ← run c g 1978 7 1971 z
    let z ← alu (← c[2081]?) z
    run c g 2316 46 2270 z
  else
    let z ← alu (← c[143]?) z
    run c g 397 49 348 z

def slot (a d : Bool) := if a then (if d then 34 else 40) else (if d then 6 else 86)
def outcome (c : Code) (g : Sync.Graph) (h : Nat) (alt : Bool)
    (flag pitch : Nat) := do
  let z ← slice c g h alt flag pitch
  return (← pair64 z.regs (slot alt false),← pair64 z.regs (slot alt true))

def inputs : List (Nat × Nat) :=
  [(0,two 0xc00a0e02 0xb0),(1,two 0xc0020002 0x60),(3,0xbed20007),(5,0xbf8cc07f),
   (7,saveSlot 238 0 0),(14,two 0xc0020002 0xc4),(15,0xbf8cc07f),(17,saveSlot 238 3 0),
   (29,two 0xc0021382 0x228),(143,0x8e008706),(215,saveSlot 238 32 6),(349,saveSlot 238 38 78),
   (1869,loadSlot 238 38 78),(1875,loadSlot 238 32 6),(2081,0x8e348704)]

def matchABI (c : Code) (g : Sync.Graph) :=
  (List.range 2).all fun h => [false,true].all fun a =>
    outcome c g h a 0 256 == some (129*h+128*a.toNat,256*h+128*a.toNat)

def accepts (c : Code) := (Sync.graph c).any fun g =>
  (inputs.all fun p => c[p.1]? == some p.2) && moreDeps.all (path c g) && matchABI c g &&
    outcome c g 1 true 0 129 == some (257,257)

-- Use the register pair actually produced by the slice, without
-- assuming a pitch on the register side of the relation.
def bind (base off : Nat) : Env := fun i =>
  match i with
  | 0 => base%Raw.radix
  | 1 => base/Raw.radix
  | 2 => off%Raw.radix
  | 3 => off/Raw.radix
  | _ => 0

def ReadyAt (c : Code) (g : Sync.Graph) (h : Nat) (s : Site) (base : Nat) (d : Bool) :=
  ∃ l m, outcome c g h s.alt 0 256 = some (l,m) ∧ setup (bind base (if d then m else l)) s h base d

def Formed (c : Code) :=
  ∃ g, Sync.graph c = some g ∧ (∀ p ∈ inputs, c[p.1]? = some p.2) ∧
    (∀ d ∈ moreDeps, Reaches c g d) ∧
    (∀ h, h < 2 → ∀ s base d, ReadyAt c g h s base d) ∧
    outcome c g 1 true 0 129 = some (257,257)

theorem formed (ok : accepts c = true) : Formed c := by
  cases hg : Sync.graph c with
  | none => simp [accepts,hg] at ok
  | some g =>
    simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨args,links⟩,test⟩,wrong⟩ := ok
    refine ⟨g,hg,args,fun d hd => reaches (links d hd),?_,wrong⟩
    intro h hh s base d
    have found := List.all_eq_true.mp (List.all_eq_true.mp test h (List.mem_range.mpr hh))
      s.alt (by cases s.alt <;> simp)
    refine ⟨_,_,beq_iff_eq.mp found,⟨rfl,rfl⟩,?_⟩
    have := Bool.toNat_le s.alt
    cases d <;> simp only [Small,pair,Address.eval,bind,Raw.radix,firstRow,
      Bool.false_eq_true,↓reduceIte] <;> constructor <;> omega

#print axioms formed

def Addressed (c : Code) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ h s t d base, h < 2 → s ∈ sites → t < 256 → row s t < pitch d → base + 8*pitch d ≤ 2^64 →
      ∃ l m u, outcome c g h s.alt 0 256 = some (l,m) ∧ pointer c s d t = some u ∧
        Holds (bind base (if d then m else l)) u (pos base h (row s t) d) ∧
        pos base h (row s t) d + 4 ≤ base + 8*pitch d

theorem addressed (p : Checked c) (q : Formed c) : Addressed c := by
  obtain ⟨g,hg,_,_,check⟩ := p
  obtain ⟨g',hg',_,_,all,_⟩ := q
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨g,hg,?_⟩
  intro h s t d base hh hs ht live mem
  obtain ⟨l,m,e,ready⟩ := all h hh s base d
  refine ⟨l,m,?_⟩
  obtain ⟨u,a,b,fits⟩ := address (show request c s d = some (delta s) from by
    cases d
    · exact (check s hs).1
    · exact (check s hs).2.1) ready hh ht live mem
  exact ⟨u,e,a,b,fits⟩

#print axioms addressed

end Scalar

end Hcu.Attention.QueryStats
