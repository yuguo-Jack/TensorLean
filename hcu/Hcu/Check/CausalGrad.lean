import Hcu.Check.CausalTail

namespace Hcu.Attention.CausalGrad
open Address Expr Raw

-- Four groups per function. dQ covers the two 64-row halves of a
-- 128-row block. dK and dV have separate streams in the same arm.
structure Site where
  q : Bool
  alt : Bool
  second : Bool
  deriving DecidableEq, Repr

def site (q : Bool) (i : Nat) : Site := ⟨q,2 ≤ i,i%2 == 1⟩
def spill (s : Site) := if s.q then 238 else 213
def stride (s : Site) := if s.q then (if s.alt then 72 else 12) else if s.second then 50 else 48
def first (s : Site) :=
  if s.q then
    if s.alt then (if s.second then 3654 else 3539) else if s.second then 1794 else 1678
  else (if s.alt then 3762 else 1881) + s.second.toNat
def dst (s : Site) :=
  if s.q then (if s.second then 17 else if s.alt then 22 else 23)
  else (if s.alt then 0 else 1) + 2*s.second.toNat
def gate (s : Site) :=
  if s.q then
    if s.alt then (if s.second then 3616 else 3509) else if s.second then 1756 else 1645
  else if s.alt then 3688 else 1803
def stop (s : Site) :=
  if s.q then
    if s.alt then (if s.second then 3722 else 3614) else if s.second then 1862 else 1750
  else if s.alt then 3907 else 2025

-- Model the lane spill slots independently of the thread's own VGPR.
-- Each writelane updates only the selected slot of the spill vector.
def step (v : Nat) (s : State) (w y : Nat) : Option State := do
  let d := w%256
  let l := y/512
  if w/256 == 0xd28900 then
    guard (d < 104 && y%512 == 256+v && 128 ≤ l && l < 192)
    return write s d (src s (512+(l-128)))
  if w/256 == 0xd28a00 then
    guard (d == v && y%512 < 104 && 128 ≤ l && l < 192)
    return write s (512+(l-128)) (src s (y%512))
  if w/2^23 == 0xbe80/128 then
    let r := w/65536%128
    guard (r < 103 && d < 103)
    if w/256%256 == 1 then return put s r (both s d)
    guard (w/256%256 == 0)
    return write s r (src s d)
  if w/2^25 == 16 then
    return write s (256+w/2^17%256) (bin .shr (src s (256+w/512%256)) (src s (w%512)))
  advance s w y

def prefixPC (s : Site) : List Nat :=
  if s.q then
    if s.alt then [2323] ++ List.range' 3484 24 else [404,1589] ++ List.range' 1600 40
  else if s.alt then [2377,2389,2393,2401,2653] else [425,429,433,437,745]

def replay (c : Code) (s : Site) : Option Pair := do
  let mut u : State := {file := (Array.range 576).map reg}
  for pc in prefixPC s do
    u ← step (spill s) u (fst c pc) (snd c pc)
  for pc in [gate s+1:first s] do
    if pc+1 == first s && !s.q && s.second then
      guard (fst c pc/4096 == 0xdc708)
    else
      u ← step (spill s) u (fst c pc) (snd c pc)
  return both u (256+dst s)

def slot (n : Nat) := reg (512+n)
def sum3 (a b c : Expr) := bin .add (bin .add a b) c
def fromBase (p a b c : Pair) := plus (plus (plus p (twice a)) (twice b)) (twice c)

def origin (s : Site) : Pair :=
  if s.q then
    if s.alt then fromBase (pair 519) (pair 4)
        (reg 40,sum3 (reg 51) (reg 50) (reg 9))
        (reg 18,sum3 (reg 58) (reg 57) (reg 56))
    else fromBase (pair 519) (pair 4)
        (slot 42,sum3 (slot 40) (slot 39) (slot 41))
        (slot 47,sum3 (slot 45) (slot 44) (slot 46))
  else if !s.second then fromBase (pair 523) (pair 2)
      (pair (if s.alt then 38 else 54)) (pair (if s.alt then 36 else 52))
  else fromBase (pair 525) (pair 4)
      (times (pair 50) (if s.alt then (reg 46,reg 35) else (reg 56,slot 56)))
      (times (pair 537) (reg 34,if s.alt then reg 9 else slot 52))

def rExpr (s : Site) :=
  if s.q then
    let top := bin .band (bin .shr (if s.alt then reg 90 else slot 53) (lit 2)) (lit 0x3ffffff0)
    let r := bin .bor top (bin .band (lit 15) (vr 0))
    if s.second then bin .add (lit 64) r else r
  else CausalTail.rowExpr

def laneExpr := bin .shl (bin .band (lit 6) (bin .shr (vr 0) (lit 3))) (lit 1)

def index (s : Site) : Pair :=
  let p := pair (stride s)
  twice (bin .mul p.1 (rExpr s),bin .add (bin .mul p.2 (rExpr s)) (bin .mulHi p.1 (rExpr s)))

def expected (s : Site) : Pair :=
  let u := plus (origin s) (index s)
  (bin .add u.1 laneExpr,bin .add (bin .add (lit 0) u.2) (bin .carry u.1 laneExpr))

-- At these cuts the head and block products have been split into
-- low/high words, except for V, whose last two products are still live.
def Inputs (e : Env) (s : Site) (base h m t : Nat) :=
  e 256 = t ∧ Small e (pair (stride s)) 256 ∧
  if s.q then
    Holds e (pair 519) base ∧ Small e (pair 4) 0 ∧
    if s.alt then e 90 = 64*(t/64) ∧
      Small e (reg 40,sum3 (reg 51) (reg 50) (reg 9)) (256*m) ∧
      Small e (reg 18,sum3 (reg 58) (reg 57) (reg 56)) (128*h)
    else e 565 = 64*(t/64) ∧
      Small e (slot 42,sum3 (slot 40) (slot 39) (slot 41)) (256*m) ∧
      Small e (slot 47,sum3 (slot 45) (slot 44) (slot 46)) (128*h)
  else if !s.second then
    Holds e (pair 523) base ∧ Small e (pair 2) 0 ∧
    Small e (pair (if s.alt then 38 else 54)) (256*m) ∧
    Small e (pair (if s.alt then 36 else 52)) (128*h)
  else
    Holds e (pair 525) base ∧ Small e (pair 4) 0 ∧
    Small e (if s.alt then (reg 46,reg 35) else (reg 56,slot 56)) m ∧
    Small e (pair 537) 128 ∧ Small e (reg 34,if s.alt then reg 9 else slot 52) h

def bias (s : Site) := if s.q && s.second then 64 else 0
def localRow (s : Site) (t : Nat) := bias s + CausalTail.row t
def pointer (s : Site) (base h m t : Nat) :=
  base + 512*(m+localRow s t) + 256*h + 4*CausalTail.lane t

theorem fromParts {e p a b c base h m} (hp : Holds e p base) (ha : Small e a 0)
    (hb : Small e b (256*m)) (hc : Small e c (128*h))
    (mem : base + 66048 ≤ 2^64) (hh : h < 2) (hm : m < 129) :
    Holds e (fromBase p a b c) (base+512*m+256*h) := by
  have aux {x y} (hy : Small e x y) (lt : y < 2^31) : Small e (twice x) (2*y) := by
    simp only [Small,twice,Address.eval,hy.1,hy.2,radix]
    constructor <;> omega
  have off := addZero hp (aux ha (by decide)) (by omega)
  have row := addSmall off (aux hb (by omega)) (by omega)
  have out := addSmall row (aux hc (by omega)) (by omega)
  rwa [show base+512*m+256*h = base+2*(256*m)+2*(128*h) by omega]

theorem originOK {e s base h m t} (inp : Inputs e s base h m t)
    (mem : base + 66048 ≤ 2^64) (hh : h < 2) (hm : m < 129) :
    Holds e (origin s) (base+512*m+256*h) := by
  obtain ⟨_,strd,data⟩ := inp
  unfold origin
  split
  next hq =>
    rw [ite_eq_left hq] at data
    obtain ⟨p,a,more⟩ := data
    split
    next alt =>
      rw [ite_eq_left alt] at more
      exact fromParts p a more.2.1 more.2.2 mem hh hm
    next alt =>
      rw [ite_eq_right alt] at more
      exact fromParts p a more.2.1 more.2.2 mem hh hm
  next hq =>
    rw [ite_eq_right hq] at data
    split
    next hk =>
      rw [ite_eq_left hk] at data
      exact fromParts data.1 data.2.1 data.2.2.1 data.2.2.2 mem hh hm
    next hv =>
      rw [ite_eq_right hv] at data
      obtain ⟨p,a,x,y,z⟩ := data
      have strideV : stride s = 50 := by simp [stride,hq]; cases hs : s.second <;> simp_all
      rw [strideV] at strd
      have u := addZero p (show Small e (twice (pair 4)) 0 by
        simp [Small,twice,Address.eval,a.1,a.2]) (by omega)
      have v := addSmall u (factor strd x (by omega)) (by omega)
      have d := addSmall v (factor y z (by omega)) (by omega)
      rwa [show base+512*m+256*h = base+2*(256*m)+2*(128*h) by omega]

theorem thread {e s base h m t} (inp : Inputs e s base h m t) (ht : t < 256) :
    Address.eval e (rExpr s) = localRow s t ∧ Address.eval e laneExpr = 4*CausalTail.lane t := by
  obtain ⟨tid,_,p⟩ := inp
  change e (256+0) = t at tid
  have rows : ∀ i : Fin 256,
      ((48 &&& (i.val >>> 2)) ||| (15 &&& i.val)) = CausalTail.row i ∧
      ((((64*(i.val/64)) >>> 2) &&& 0x3ffffff0) ||| (15 &&& i.val)) = CausalTail.row i ∧
      (((6 &&& (i.val >>> 3)) <<< 1)%radix) = 4*CausalTail.lane i := by decide +kernel
  obtain ⟨r,q,b⟩ := rows ⟨t,ht⟩
  simp only at r q b
  refine ⟨?_,by simpa only [laneExpr,vr,Address.eval,tid] using b⟩
  by_cases hq : s.q = true
  · rw [ite_eq_left hq] at p
    have wave : Address.eval e (if s.alt then reg 90 else slot 53) = 64*(t/64) := by
      split
      next a => rw [ite_eq_left a] at p; exact p.2.2.1
      next a => rw [ite_eq_right a] at p; exact p.2.2.1
    have small : CausalTail.row t < 64 := by unfold CausalTail.row; omega
    cases hs : s.second <;>
      simp only [rExpr,hq,hs,Bool.false_eq_true,↓reduceIte,Address.eval,vr,tid,wave,q,
        localRow,bias,Bool.true_and,radix] <;> omega
  · simp only [rExpr,hq,↓reduceIte,localRow,bias,
      Bool.false_and,Bool.false_eq_true,Nat.zero_add,CausalTail.rowExpr,Address.eval,vr,tid,r]

theorem physical {e s base h m t} (inp : Inputs e s base h m t)
    (mem : base + 66048 ≤ 2^64) (hh : h < 2) (ht : t < 256)
    (live : m + localRow s t < 129) :
    Holds e (expected s) (pointer s base h m t) := by
  have origin' := originOK inp mem hh (by omega)
  obtain ⟨r,b⟩ := thread inp ht
  have l := inp.2.1
  have idx : Small e (index s) (512*localRow s t) := by
    simp only [index,Small,twice,Address.eval,l.1,l.2,r,radix,Nat.zero_mul]
    constructor <;> omega
  have a := addSmall origin' idx (by omega)
  have col : CausalTail.lane t < 4 := by unfold CausalTail.lane; omega
  simp only [expected,Holds,Address.eval,b,a.1,a.2,radix,pointer]
  constructor <;> omega

-- Track SGPRs, VGPRs, and individual lanes of the compiler spill.
-- Ordinary VGPR overwrites invalidate every spill slot in the register.
def safe (q : Bool) (c : Code) (i r : Nat) : Bool := Id.run do
  let w := fst c i
  let y := snd c i
  let v := if q then 238 else 213
  if r ≥ 512 && w/256 == 0xd28a00 then
    return w%256 != v || (128 ≤ y/512 && y/512 < 192 && r != 512+(y/512-128))
  let reg := if r < 512 then r else 256+v
  if reg ≥ 256 && [0xd289,0xdc7c].contains (w/65536) then return true
  if w/2^23 == 0xbe80/128 && w/256%256 == 33 then
    return Dense.regs (w/65536%128) 2 &&& Dense.regs reg 1 == 0 && reg != 126 && reg != 127
  return CausalTail.protectedReg c i reg

def deps (q : Bool) : List CausalTail.Dep :=
  if q then
    [(400,408,467),(408,497,268),(404,497,469),(497,530,262),
     (497,542,262),(542,558,262),(529,558,1),(2319,2327,467),
     (2327,2410,268),(2323,2410,469),(2410,2421,262),(2410,2445,262),
     (2445,2450,262),(2419,2450,12),(530,532,12),(530,533,13),(558,560,12),(558,561,13),
     (532,1641,561),(533,1642,562),(560,1752,563),(561,1753,564),
     (2421,3508,2),(2421,3508,3),(2450,3615,0),(2450,3615,1),
     (2,735,90),(735,1589,565),(404,1639,469),(2323,3507,469),
     (1639,1757,278),(3507,3617,277),(1617,1785,277),(3506,3645,256),
     (1635,1782,1),(1636,1760,3),(3502,3642,6),(3503,3620,7),
     (0,404,256),(0,1610,256),(0,2323,256),(0,3493,256),
     (2,3504,90),(1589,1637,90),(1607,1611,3),(1611,1622,3),(1612,1615,6),
     (1615,1628,10),(1618,1628,11),(1620,1634,6),(1622,1634,7)]
  else
    [(750,907,12),(750,908,13),(907,1799,573),(908,1800,574),
     (2658,3687,0),(2658,3687,1),(425,433,299),(429,745,267),
     (433,745,268),(437,1858,406),(745,1814,409),(745,1835,409),
     (2377,2393,299),(2389,2653,266),(2393,2653,267),(2401,3739,405),
     (2653,3697,408),(2653,3715,408),(0,425,256),(0,429,256),
     (0,437,256),(0,2377,256),(0,2389,256),(0,2401,256),
     (55,1835,48),(55,1845,49),(55,1814,50),(55,1831,51),
     (55,3715,48),(55,3726,49),(55,3697,50),(55,3709,51)]

def need (q : Bool) (d : CausalTail.Dep) (i : Nat) :=
  let (a,b,_) := d
  if q && a == 2 && b == 3504 then (2 < i && i ≤ 511) || (1590 ≤ i && i ≤ b) else
  (a < i && i ≤ b) || (!q && 3908 ≤ i && i ≤ 3934 && a ≤ 2612 && b ≥ 2653)

-- Restore the first lane ID on one predecessor arm. The other
-- comes directly from READFIRSTLANE. The chain 2→735→1589 protects
-- the separate spill into v238[53] feeding the restore.
def defines (q : Bool) (d : CausalTail.Dep) (i : Nat) :=
  i == d.1 || (q && d == (2,3504,90) && i == 1589)

def valid (q : Bool) := CausalTail.Path.valid (defines q) (need q) (safe q)

def full (q : Bool) : List Nat :=
  if q then [2,400,404,408,497,530,542,558,1610,1639,1640,1751,2319,2323,2327,2410,2421,2445,2450,3493,3507,3508,3615]
  else [425,429,433,437,745,750,1798,2377,2389,2393,2401,2653,2658,3687]

def maskRow (c : Code) (s : Site) : Option Expr := do
  let pcs := if s.q then
    if s.alt then [2319,2323,2327,2410] ++ (if s.second then [2445] else [])
    else [400,404,408,497] ++ (if s.second then [542] else [])
  else prefixPC s
  let mut u : State := {}
  for i in pcs do
    u ← step (spill s) u (fst c i) (snd c i)
  return src u (256+(if s.q then 6 else if s.alt then 152 else 153))

def compareExpr (s : Site) :=
  if s.q && s.second then bin .bor (lit 64) CausalTail.rowExpr else CausalTail.rowExpr

def cmp (dst a v : Nat) := two (0xd0c40000+dst) (a+512*(256+v))
def minus (dst a b : Nat) := 0x81800000 + 65536*dst + 256*b + a
def saveSlot (v lane r : Nat) := two (0xd28a0000+v) (r+512*(128+lane))
def loadSlot (v lane r : Nat) := two (0xd2890000+r) (256+v+512*(128+lane))
def viaSpill (c : Code) (v lane fromPC toPC old : Nat) :=
  c[fromPC]? == some (saveSlot v lane 12) &&
  c[fromPC+1]? == some (saveSlot v (lane+1) 13) &&
  c[toPC-1]? == some (0xbe80017e + 65536*old) &&
  c[toPC]? == some (loadSlot v lane 6) && c[toPC+1]? == some (loadSlot v (lane+1) 7) &&
  c[toPC+2]? == some (0x86860600+old) && c[toPC+3]? == some 0xbefe0106

def guards (c : Code) (q : Bool) :=
  if q then
    c[0]? == some (two (0xc00a0000 + 64*56+2) 0xb0) &&
    c[2]? == some (0x7e000500 + 2^17*90) &&
    c[735]? == some (saveSlot 238 53 90) && c[1589]? == some (loadSlot 238 53 90) &&
    c[529]? == some (minus 1 81 0) && c[530]? == some (cmp 12 1 6) &&
    c[558]? == some (cmp 12 1 6) && viaSpill c 238 49 532 1641 4 &&
    viaSpill c 238 51 560 1752 4 && c[2419]? == some (minus 12 95 52) &&
    c[2421]? == some (cmp 2 12 6) && c[2450]? == some (cmp 0 12 6) &&
    c[3508]? == some 0xbe842002 && c[3615]? == some 0xbe822000
  else
    c[0]? == some (two (0xc00a0000 + 64*44+2) 0xb0) &&
    c[55]? == some (two (0xc00a0000 + 64*48+2) 0x2f0) &&
    c[746]? == some (minus 0 66 56) && c[750]? == some (cmp 12 0 153) &&
    viaSpill c 213 61 907 1799 0 && c[2654]? == some (minus 0 59 46) &&
    c[2658]? == some (cmp 0 0 152) && c[3687]? == some 0xbe862000

def arm (c : Code) (g : Sync.Graph) (s : Site) (b : WidePack.Group) :=
  decide (b.addr = dst s ∧ b.first = first s) &&
  decide (replay c s = some (expected s) ∧ maskRow c s = some (compareExpr s)) &&
  fst c (gate s)/65536 == 0xbf88 &&
  decide (g[gate s]? = some (.edge (gate s+1) (stop s))) &&
  WidePack.linearIn g (gate s-1) (stop s-1) &&
  (List.range' (gate s+1) (stop s - gate s - 1)).all (fun j =>
    decide (g[j]? = some (.edge (j+1) (j+1))) && safe s.q c j 126 && safe s.q c j 127) &&
  b.routes.toList.all (fun r => decide (gate s < r.store ∧ r.store < stop s))

def accepts (c : Code) (q : Bool) (bs : List WidePack.Group) (l : Reconverge.Labels) :=
  guards c q && (full q).all (fun i => decide (Reconverge.label l i = .full)) &&
  decide (bs.length = 4) && (Sync.graph c).any fun g =>
    (deps q).all (valid q c g) &&
    (List.range 4).all fun i => bs[i]?.any (arm c g (site q i))

def laneEnabled (e : Env) (x : Expr) (m : Nat) :=
  decide (CausalTail.signed (Address.eval e x) < CausalTail.signed ((129+radix-m)%radix))

theorem predicate {e s base h m t} (inp : Inputs e s base h m t)
    (hm : m < 129) (ht : t < 256) :
    laneEnabled e (compareExpr s) m = true ↔ m + localRow s t < 129 := by
  have eq : Address.eval e (compareExpr s) = localRow s t := by
    have id : e (256+0) = t := inp.1
    have all : ∀ a : Bool, ∀ i : Fin 256,
        let r := (48 &&& (i.val >>> 2)) ||| (15 &&& i.val)
        (if a then 64 ||| r else r) = (if a then 64 else 0) + CausalTail.row i := by decide +kernel
    unfold compareExpr localRow bias
    split <;> simp only [CausalTail.rowExpr,vr,Address.eval,id] <;>
      first | exact all true ⟨t,ht⟩ | exact all false ⟨t,ht⟩
  have bound : localRow s t < 128 := by
    unfold localRow bias CausalTail.row
    split <;> omega
  have a : localRow s t < 2^31 := by omega
  have b : (129+radix-m)%radix < 2^31 := by unfold radix; omega
  simp only [laneEnabled,eq,decide_eq_true_eq,CausalTail.signed,ite_eq_left a,ite_eq_left b]
  unfold radix
  omega

def slotAddress (s : Site) (base h m t k b : Nat) :=
  pointer s base h m t + 16*k + 2*b

theorem ownership {t k b r j h m base : Nat} (s : Site) (hr : r < 64) (hj : j < 128) :
    t < 256 ∧ k < 16 ∧ b < 2 ∧
      slotAddress s base h m t k b = CausalTail.target base h (m+bias s+r) j ↔
    t = Placement.owner r j ∧ k = j/8 ∧ b = j%2 := by
  unfold slotAddress pointer CausalTail.target localRow CausalTail.row CausalTail.lane
    Placement.owner
  constructor
  · rintro ⟨ht,hk,hb,e⟩
    have col : 4*(t/16%4)+16*k+2*b = 2*j := by omega
    have lane := (WidePack.unique hj).2.2.2.2 (t/16%4) k b (by omega) hk hb col
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    omega

def Located (c : Code) (g : Sync.Graph) (s : Site) (b : WidePack.Group) :=
  ∃ a cmpRow, replay c s = some a ∧ maskRow c s = some cmpRow ∧
    g[gate s]? = some (.edge (gate s+1) (stop s)) ∧
    (∀ e base h m t, Inputs e s base h m t → base+66048 ≤ 2^64 → h < 2 →
      m < 129 → t < 256 →
      (laneEnabled e cmpRow m = true ↔ m+localRow s t < 129) ∧
      (laneEnabled e cmpRow m = true → Holds e a (pointer s base h m t))) ∧
    ∀ base h m r j, base+66048 ≤ 2^64 → h < 2 → r < 64 → j < 128 →
      m + bias s + r < 129 →
      let t := Placement.owner r j
      let k := j/8
      let half := j%2
      t < 256 ∧ m+localRow s t < 129 ∧
      slotAddress s base h m t k half = CausalTail.target base h (m+bias s+r) j ∧
      slotAddress s base h m t k half + 2 ≤ base+66048 ∧
      (∀ u v w, u < 256 → v < 16 → w < 2 →
        slotAddress s base h m u v w = slotAddress s base h m t k half →
        u = t ∧ v = k ∧ w = half) ∧
      ∃ p, b.routes[k]? = some p ∧ Pack.Payload c p ∧
        c[p.store]? = some (two (0xdc708000+16*k) (0x7f0000+256*p.data+dst s)) ∧
        WidePack.Unchanged c (first s) p.store (dst s) ∧
        WidePack.Unchanged c (first s) p.store (dst s+1) ∧
        ∀ xs, WidePack.Arrive g p.store xs → gate s ∈ xs ∧
          p.left ∈ xs ∧ p.right ∈ xs ∧ p.pack ∈ xs

theorem locate {c g s b} (ok : arm c g s b = true) (pack : WidePack.Correct c g b) :
    Located c g s b := by
  simp only [arm,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨addr,start⟩,eq,mask⟩,_⟩,branch⟩,linear⟩,_⟩,rng⟩ := ok
  refine ⟨expected s,compareExpr s,eq,mask,branch,?_,?_⟩
  · intro e base h m t he mem hh hm ht
    have iff := predicate he hm ht
    exact ⟨iff,fun act => physical he mem hh ht (iff.mp act)⟩
  intro base h m r j mem hh hr hj live
  dsimp only
  obtain ⟨ht,hk,_,a⟩ := (ownership (base:=base) (h:=h) (m:=m) s hr hj).mpr
    ⟨rfl,rfl,rfl⟩
  have rc : CausalTail.row (Placement.owner r j) = r := by
    unfold CausalTail.row Placement.owner
    omega
  refine ⟨ht,by unfold localRow; omega,a,?_,?_,?_⟩
  · rw [a]; unfold CausalTail.target; omega
  · intro u v w hu hv hw e
    exact (ownership s hr hj).mp ⟨hu,hv,hw,e.trans a⟩
  obtain ⟨p,rp,pay,word,ua,ub,prior⟩ := pack.2 _ hk
  rw [addr] at word ua ub
  rw [start] at ua ub
  obtain ⟨lo,hi⟩ := rng p (by
    obtain ⟨lt,e⟩ := getElem?_eq_some_iff.mp rp
    exact List.mem_iff_getElem.mpr ⟨j/8,by simpa using lt,by simpa using e⟩)
  exact ⟨p,rp,pay,word,ua,ub,fun xs arr =>
    ⟨WidePack.visit linear arr (by omega) _ (by omega) lo,prior xs arr⟩⟩

def Certified (c : Code) (q : Bool) (bs : List WidePack.Group) :=
  guards c q = true ∧ ∃ g, Sync.graph c = some g ∧ bs.length = 4 ∧
    (∀ d ∈ deps q, CausalTail.Path.Reaching (defines q) (safe q) c g d) ∧
    (∀ i ∈ full q, ∀ s, Reconverge.Reaches c g i s → s.active = -1) ∧
    ∀ i, i < 4 → ∃ b, bs[i]? = some b ∧ arm c g (site q i) b = true ∧
      Located c g (site q i) b

theorem certify {c q bs l} (ok : accepts c q bs l = true)
    (wave : Reconverge.accepts c l = true) (pack : WidePack.Checked c bs) :
    Certified c q bs := by
  obtain ⟨_,g,graph,all⟩ := pack
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,graph,
    Option.any_some,List.mem_range] at ok
  obtain ⟨⟨⟨guard',full'⟩,size⟩,safe',each⟩ := ok
  refine ⟨guard',g,graph,size,fun d hd => CausalTail.Path.reaching (defines q) (need q)
    (safe q) (safe' d hd),?_,?_⟩
  · intro i hi s reach
    simp only [Reconverge.accepts,graph] at wave
    have inv := Reconverge.invariant wave reach
    rw [full' i hi] at inv
    exact inv
  intro i hi
  have test := each i hi
  have lt : i < bs.length := by omega
  let b := bs[i]
  have eq : bs[i]? = some b := getElem?_eq_some_iff.mpr ⟨lt,rfl⟩
  have ab : arm c g (site q i) b = true := by simpa [eq] using test
  exact ⟨b,eq,ab,locate ab (all b (List.mem_of_getElem? eq))⟩

#print axioms certify

-- Test the transfers separately from the input hash. Per arm erase
-- a row source, the first multiply-add, a lane offset and a high add.
def edits (q : Bool) (i : Nat) :=
  if q then [[404,1646,1617,1670],[1757,1762,1617,1786],
             [2323,3510,3506,3534],[3617,3622,3506,3646]][i]!
  else [[745,1835,1864,1872],[745,1814,1864,1876],
        [2653,3715,3745,3754],[2653,3697,3745,3757]][i]!

def rejects (c : Code) (q : Bool) :=
  (List.range 4).all (fun i => (edits q i).all fun pc =>
    decide (replay (c.set! pc 0xbf800000) (site q i) ≠ some (expected (site q i)))) &&
  (if q then [530,532,558,735,1589,1641,1752,2421,2450,3508,3615]
    else [750,907,908,1799,1800,2658,3687]).all (fun i => !guards (c.set! i (c[i]! ^^^ 1)) q) &&
  (Sync.graph c).any fun g =>
    let reg := if q then 238 else 213
    let lane := if q then 49 else 61
    let d := if q then (532,1641,561) else (907,1799,573)
    !valid q (c.set! 990 (saveSlot reg lane 8)) g d &&
    valid q (c.set! 990 (saveSlot reg (lane-1) 8)) g d

end Hcu.Attention.CausalGrad
