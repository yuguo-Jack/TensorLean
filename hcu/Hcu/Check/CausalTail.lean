import Hcu.Check.Wide
import Hcu.Check.Address
import Hcu.Check.Pipeline
import Hcu.Check.WidePack
import Hcu.Check.Reconverge

namespace Hcu.Attention.CausalTail
open Address Raw Expr

-- Launch [2,1,3]. The z axis visits the row blocks in reverse.
def tile (z : Nat) := 2-z
def startRow (z : Nat) := 64*tile z
def rowExpr := bin .bor (bin .band (lit 48) (bin .shr (vr 0) (lit 2)))
  (bin .band (lit 15) (vr 0))
def laneExpr := bin .band (lit 12) (bin .shr (vr 0) (lit 2))

def shift7 (x : Pair) : Pair :=
  (bin .shl x.1 (lit 7),bin .bor (bin .shl x.2 (lit 7)) (bin .shr x.1 (lit 25)))

def startExpr : Pair :=
  plus (bump (plus (pair 58) (twice (pair 60))) 54 6)
    (shift7 (times (pair 30) (reg 56, reg 29)))

def indexExpr : Pair :=
  twice (bin .mul (reg 30) rowExpr,
    bin .add (bin .mul (reg 31) rowExpr) (bin .mulHi (reg 30) rowExpr))

def expected : Pair :=
  let u := plus startExpr indexExpr
  (bin .add u.1 laneExpr, bin .add (bin .add (lit 0) u.2) (bin .carry u.1 laneExpr))

-- Selected vector slice from entry and full scalar address block.
-- v0 is tid. Projection assumes the omitted instructions preserve the
-- live vector operands and the lane is enabled at their definitions.
def replay (c : Code) : Option (Expr × Pair) := do
  let mut s : State := {}
  for pc in [226,231,234,237,397] do
    let w ← c[pc]?
    guard (w < radix)
    if w/2^25 == 16 then
      s := write s (256+w/2^17%256) (bin .shr (src s (256+w/512%256)) (src s (w%512)))
    else
      s ← advance s w 0
  let cmp := src s (256+66)
  for pc in [1537:1558] do
    let w ← c[pc]?
    guard (w < radix)
    if w/2^23 == 0x8e80/128 && w/256%256 == 135 then
      s := {put s (w/65536%128) (shift7 (both s (w%256))) with scc := unknown}
    else
      s ← advance s w 0
  -- The optional statistics arm may destroy everything except these
  -- live values. No reliance on its final carry flag or scratch pairs.
  let mut u : State := {file := Array.replicate 512 unknown}
  for i in [7,12,30,31,322,323] do u := write u i (src s i)
  for pc in [1639:1667] do
    u ← advance u (fst c pc) (snd c pc)
  return (cmp,both u 257)

-- Ignore no unclassified destination. BUFFER loads here target LDS.
def protectedReg (c : Code) (pc r : Nat) : Bool := Id.run do
  let w := fst c pc
  let hi := w/65536
  if hi == 0xbe84 && w/256%256 == 33 then
    return r != 4 && r != 5 && r != 126 && r != 127
  let some mask := Reconverge.effects w | return false
  if r < 256 then return mask &&& Dense.regs r 1 == 0
  if hi == 0xe05d then return w.testBit 16
  if let some (d,n) := Pipeline.destination w (snd c pc) then
    return r < 256+d || 256+d+n ≤ r
  return (0x8000 ≤ hi && hi < 0xd000) || hi == 0xdc70 || hi/256 == 0xd0 ||
    w/2^25 == 62 || (w/2^25 == 63 && w/512%256 == 2)

abbrev Dep := Nat × Nat × Nat
-- A demand set for each use. The out-of-line entry arm jumps back
-- into the prefix and never reaches the body except via that prefix.
def need (d : Dep) (i : Nat) :=
  let (a,b,_) := d
  if 1116 ≤ i && i ≤ 1126 then a ≤ 161 && 161 ≤ b else a < i && i ≤ b

def deps : List Dep :=
  [(0,226,256),(0,231,256),(0,20,8),(4,25,9),(20,25,4),(0,1545,6),
   (226,237,258),(231,234,257),(234,237,259),(231,397,257),
   (237,291,322),(237,1639,322),(237,1646,322),(397,1662,323),
   (291,1637,0),(291,1637,1),(190,290,35),(1556,1659,7),(1557,1640,12),
   (25,190,56),(25,1554,56),(9,1539,58),(9,1541,59),(10,1639,30),
   (10,1646,31),(11,1545,54),(11,1543,55),(222,1538,7),(224,1548,29)]

namespace Path
variable (defines : Dep → Nat → Bool) (need : Dep → Nat → Bool) (protectedReg : Code → Nat → Nat → Bool)

def edgeOK (c : Code) (d : Dep) (i j : Nat) :=
  !need d j || defines d i || (need d i && protectedReg c i d.2.2)

def valid (c : Code) (g : Sync.Graph) (d : Dep) :=
  !need d 0 && need d d.2.1 && (List.range g.size).all fun i =>
    Exec.Targets (edgeOK defines need protectedReg c d i) g[i]!


def Reaching (c : Code) (g : Sync.Graph) (d : Dep) :=
  ∀ xs, WidePack.Arrive g d.2.1 xs → ∃ producer newer older, defines d producer = true ∧
    xs = newer ++ producer :: older ∧ ∀ i ∈ newer, protectedReg c i d.2.2 = true

theorem reaching {c g d} (h : valid defines need protectedReg c g d = true) : Reaching defines protectedReg c g d := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  suffices aux : ∀ j xs, WidePack.Arrive g j xs → need d j = true →
      ∃ producer newer older, defines d producer = true ∧ xs = newer ++ producer :: older ∧
        ∀ i ∈ newer, protectedReg c i d.2.2 = true from fun xs p => aux _ xs p h.1.2
  intro j xs path
  induction path with
  | start => intro t; simp [t] at h
  | @next i j n xs prior node edge ih =>
    intro hj
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have good := h.2 i lt
    rw [getElem!_pos g i lt,eq] at good
    have step : edgeOK defines need protectedReg c d i j = true := by
      cases n with
      | halt => contradiction
      | barrier k => change j = k at edge; subst j; exact good
      | edge a b =>
        change j = a ∨ j = b at edge
        simp only [Exec.Targets,Bool.and_eq_true] at good
        rcases edge with rfl|rfl
        · exact good.1
        · exact good.2
    simp [edgeOK,hj] at step
    rcases step with eq | ⟨needI,safe⟩
    · exact ⟨i,[],xs,eq,rfl,by simp⟩
    obtain ⟨p,l,r,prod,e,m⟩ := ih needI
    refine ⟨p,i::l,r,prod,by simp [e],?_⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl|x
    · exact safe
    · exact m _ x

end Path

def defines (d : Dep) (i : Nat) := i == d.1

abbrev valid := Path.valid defines need protectedReg
abbrev Reaching := Path.Reaching defines protectedReg
theorem reaching {c g d} (ok : valid c g d = true) : Reaching c g d :=
  Path.reaching defines need protectedReg ok

def row (t : Nat) := 16*(t/64) + t%16
def lane (t : Nat) := (t/16)%4
def logical (z t : Nat) := startRow z + row t
def signed (x : Nat) : Int := if x < 2^31 then x else (x : Int)-radix
def enabled (z t : Nat) :=
  decide (signed (row t) < signed ((129+radix-(((3+(radix-1-z))%radix) <<< 6)%radix)%radix))
def validPC := [226,231,234,237,291,397,1637]

theorem live {z t : Nat} (gz : z < 3) (lt : t < 256) :
    enabled z t = true ↔ logical z t < 129 := by
  have shift : ∀ w : Fin 3, (((3+(radix-1-w.val))%radix) <<< 6)%radix = startRow w := by decide
  have hr : row t < 2^31 := by unfold row; omega
  have hs : (129+radix-startRow z)%radix < 2^31 := by unfold startRow tile radix; omega
  simp only [enabled,shift ⟨z,gz⟩,decide_eq_true_eq,signed,ite_eq_left hr,ite_eq_left hs]
  unfold logical startRow tile radix
  omega

theorem last {t : Nat} (lt : t < 256) :
    enabled 0 t = true ↔ t = 0 ∨ t = 16 ∨ t = 32 ∨ t = 48 := by
  rw [live (by decide) lt]
  simp only [logical,row,startRow,tile]
  omega

def Live (e : Env) (base h z t : Nat) :=
  Holds e (pair 58) base ∧ Small e (pair 60) 0 ∧ Small e (pair 54) 128 ∧
  Small e (pair 6) h ∧ Small e (pair 30) 256 ∧ Small e (reg 56,reg 29) (tile z) ∧
  e 256 = t

def addr (base h z t : Nat) := base + 512*logical z t + 256*h + 4*lane t

theorem physical {e base h z t} (inp : Live e base h z t)
    (mem : base+66048 ≤ 2^64) (head : h < 2) (gz : z < 3) (gt : t < 256)
    (act : enabled z t = true) : Holds e expected (addr base h z t) := by
  obtain ⟨u,v,w,x,y,zv,tid⟩ := inp
  have lim := (live gz gt).mp act
  unfold logical startRow at lim
  have laneLt : lane t < 4 := by unfold lane; omega
  have rowLt : row t < 64 := by unfold row; omega
  have short : Small e (twice (pair 60)) 0 := by simp [Small,twice,Address.eval,v.1,v.2]
  have b0 := addZero u short (by omega)
  have b1 := addSmall b0 (factor w x (by omega)) (by omega)
  have small : tile z < 3 := by unfold tile; omega
  have sh : Small e (shift7 (times (pair 30) (reg 56,reg 29))) (32768*tile z) := by
    have lo := zv.1
    have hi := zv.2
    change e 56 = tile z at lo
    change e 29 = 0 at hi
    simp only [Small,shift7,times,Address.eval,y.1,y.2,lo,hi,radix,Nat.zero_mul,Nat.mul_zero]
    have four : ∀ a : Fin 3,
      (((256*a.val%4294967296) <<< 7)%4294967296 = 32768*a.val ∧
       ((((((256*a.val/4294967296%4294967296+0)%4294967296+0)%4294967296) <<< 7)%4294967296)
          ||| ((256*a.val%4294967296) >>> 25)) = 0) := by decide
    exact four ⟨_,small⟩
  have b2 := addSmall b1 sh (by omega)
  have vec : Address.eval e rowExpr = row t ∧ Address.eval e laneExpr = 4*lane t := by
    change e (256+0) = t at tid
    simp only [rowExpr,laneExpr,vr,Address.eval,tid]
    have all : ∀ i : Fin 256,
        ((48 &&& (i.val >>> 2)) ||| (15 &&& i.val)) = row i ∧
        (12 &&& (i.val >>> 2)) = 4*lane i := by decide +kernel
    exact all ⟨_,gt⟩
  have idx : Small e indexExpr (512*row t) := by
    have l : e 30 = 256 := y.1
    have u : e 31 = 0 := y.2
    simp only [indexExpr,Small,twice,Address.eval,l,u,vec.1,radix,Nat.zero_mul]
    constructor <;> omega
  have b3 := addSmall b2 idx (by omega)
  change Holds e (plus startExpr indexExpr) _ at b3
  simp only [expected,Holds,Address.eval,vec.2,b3.1,b3.2,radix,addr,logical,startRow]
  constructor <;> omega

-- A writer is identified by both grid dimensions, the thread,
-- the instruction slot and which half of its dword it writes.
def Active (x z t k b : Nat) :=
  x < 2 ∧ z < 3 ∧ t < 256 ∧ k < 16 ∧ b < 2 ∧ enabled z t = true

def address (base x z t k b : Nat) := addr base x z t + 16*k + 2*b
def target (base h i j : Nat) := base + 2*(256*i + 128*h + j)

theorem bounded {base x z t k b} (a : Active x z t k b) (mem : base + 66048 ≤ 2^64) :
    base ≤ address base x z t k b ∧ address base x z t k b + 2 ≤ base+66048 ∧
    address base x z t k b + 1 < 2^64 := by
  obtain ⟨hx,hz,ht,hk,hb,act⟩ := a
  have l := (live hz ht).mp act
  unfold address addr lane
  omega

theorem ownership {base h i j x z t k b : Nat}
    (hh : h < 2) (hi : i < 129) (hj : j < 128) :
    Active x z t k b ∧ address base x z t k b = target base h i j ↔
      x = h ∧ z = 2-i/64 ∧ t = Placement.owner (i%64) j ∧ k = j/8 ∧ b = j%2 := by
  constructor
  · rintro ⟨⟨hx,hz,ht,hk,hb,ha⟩,he⟩
    have limit := (live hz ht).mp ha
    unfold address addr target at he
    have col : 4*lane t + 16*k + 2*b = 2*j := by
      have : lane t < 4 := by unfold lane; omega
      omega
    obtain ⟨hl,hs,hd⟩ := (WidePack.unique hj).2.2.2.2 _ _ _
      (show lane t < 4 by unfold lane; omega) hk hb col
    have eq : logical z t = i ∧ x = h := by omega
    unfold logical startRow row tile at eq
    unfold Placement.owner
    unfold lane at hl
    omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    have hz : 2-i/64 < 3 := by omega
    have ht : Placement.owner (i%64) j < 256 := by unfold Placement.owner; omega
    have r : logical (2-i/64) (Placement.owner (i%64) j) = i := by
      unfold logical startRow tile row Placement.owner
      omega
    refine ⟨⟨hh,hz,ht,by omega,by omega,(live hz ht).mpr (by omega)⟩,?_⟩
    unfold address addr target
    rw [r]
    unfold lane Placement.owner
    omega

-- Keep all scalar and predicate producers not decoded by replay pinned
-- to their ISA operands. The ABI stride loads and reverse z computation
-- must precede the row bound, regardless of the K loop trip count.
def guards (c : Code) : Bool :=
  c[0]? == some 0xbea20007 &&
  c[4]? == some (two (0xc0020000 + 64*9 + 2) 0x288) &&
  c[9]? == some (two (0xc0060000 + 64*58 + 2) 0x70) &&
  c[10]? == some (two (0xc00a0000 + 64*28 + 2) 0x80) &&
  c[11]? == some (two (0xc0060000 + 64*54 + 2) 0x90) &&
  c[20]? == some (0xbe800400 + 65536*4 + 8) && c[21]? == some 0xbf8cc07f &&
  c[25]? == some (0x81000000 + 65536*56 + 256*4 + 9) &&
  c[190]? == some (0x8e000000 + 65536*35 + 256*134 + 56) &&
  c[222]? == some (0x90000000 + 65536*7 + 256*159 + 6) &&
  c[224]? == some (0x90000000 + 65536*29 + 256*159 + 56) &&
  c[290]? == some (0x81800000 + 65536*37 + 256*35 + 33) &&
  c[291]? == some (two 0xd0c40000 (37 + 512*(256+66))) &&
  c[1637]? == some (0xbe802000 + 65536*2) && fst c 1638 / 65536 == 0xbf88

def flat (g : Sync.Graph) (c : Code) :=
  decide (g[1638]? = some (.edge 1639 1711)) &&
  WidePack.linearIn g 1637 1710 &&
  (List.range 72).all fun j =>
    decide (g[1639+j]? = some (.edge (1640+j) (1640+j))) &&
    Pack.unaffected (fst c (1639+j)) 512

def layout (b : WidePack.Group) :=
  decide (b.first = 1667 ∧ b.addr = 1 ∧ b.last = 1710) &&
  b.routes.toList.all fun r => decide (1667 ≤ r.store ∧ r.store ≤ 1710)

def accepts (c : Code) (bs : List WidePack.Group) (l : Reconverge.Labels) :=
  guards c && decide (replay c = some (rowExpr,expected)) &&
  decide (bs.length = 1) && bs.all layout &&
  validPC.all (fun i => decide (Reconverge.label l i = .full)) &&
  (Sync.graph c).any fun g => flat g c && deps.all (valid c g)

def One (c : Code) (g : Sync.Graph) (b : WidePack.Group) (a : Pair) :=
  ∀ base h i j, base + 66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
    let z := 2-i/64
    let t := Placement.owner (i%64) j
    let k := j/8
    let half := j%2
    Active h z t k half ∧
    address base h z t k half = target base h i j ∧
    target base h i j + 1 < base + 66048 ∧
    (∀ x z' t' k' b', Active x z' t' k' b' →
      address base x z' t' k' b' = target base h i j →
      x = h ∧ z' = z ∧ t' = t ∧ k' = k ∧ b' = half) ∧
    (∀ e, Live e base h z t → Holds e a (addr base h z t)) ∧
    ∃ r, b.routes[k]? = some r ∧ Pack.Payload c r ∧
      c[r.store]? = some (two (0xdc708000+16*k) (0x7f0001+256*r.data)) ∧
      WidePack.Unchanged c 1667 r.store 1 ∧ WidePack.Unchanged c 1667 r.store 2 ∧
      ∀ xs, WidePack.Arrive g r.store xs →
        1637 ∈ xs ∧ 1638 ∈ xs ∧ r.left ∈ xs ∧ r.right ∈ xs ∧ r.pack ∈ xs

theorem one {c g b} (hb : layout b = true) (ok : WidePack.Correct c g b)
    (l : WidePack.linearIn g 1637 1710 = true) : One c g b expected := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hb
  intro base h i j mem hh hi hj
  dsimp only
  obtain ⟨act,eq⟩ := (ownership (base:=base) hh hi hj).mpr
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  have bound := (bounded act mem).2.1
  rw [eq] at bound
  obtain ⟨_,hz,ht,hk,_,active⟩ := act
  refine ⟨?_,eq,by omega,fun _ _ _ _ _ ac e => (ownership hh hi hj).mp ⟨ac,e⟩,
    fun e he => physical he mem hh hz ht active,?_⟩
  · exact ⟨hh,hz,ht,hk,by omega,active⟩
  obtain ⟨r,route,pay,w,a,d,f⟩ := ok.2 _ hk
  obtain ⟨fst',ar,_⟩ := hb.1
  rw [ar] at w a d
  rw [fst'] at a d
  obtain ⟨low,high⟩ := hb.2 r (by
    obtain ⟨lt,eq'⟩ := getElem?_eq_some_iff.mp route
    apply List.mem_iff_getElem.mpr
    exact ⟨j/8,by simpa using lt,by simpa using eq'⟩)
  refine ⟨r,route,pay,?_,a,d,?_⟩
  · rw [w]; congr 2; omega
  intro xs arr
  have reach := WidePack.visit l arr high
  exact ⟨reach _ (by omega) (by omega),reach _ (by omega) (by omega),f xs arr⟩

def Certified (c : Code) (bs : List WidePack.Group) :=
  guards c = true ∧ ∃ g b a, Sync.graph c = some g ∧ bs = [b] ∧
    replay c = some (rowExpr,a) ∧ flat g c = true ∧
    (∀ d ∈ deps, Reaching c g d) ∧
    (∀ i ∈ validPC, ∀ s, Reconverge.Reaches c g i s → s.active = -1) ∧
    One c g b a

theorem certify {c bs l} (ok : accepts c bs l = true)
    (wave : Reconverge.accepts c l = true) (pack : WidePack.Checked c bs) :
    Certified c bs := by
  obtain ⟨_,g,graph,all⟩ := pack
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,graph,
    Option.any_some] at ok
  obtain ⟨⟨⟨⟨⟨guard',eq⟩,len⟩,each⟩,full⟩,fl,dep⟩ := ok
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  have linear := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp fl).1).2
  refine ⟨guard',g,b,expected,graph,rfl,eq,fl,fun d hd => reaching (dep d hd),?_,
    one (each b (by simp)) (all b (by simp)) linear⟩
  intro i hi s reach
  simp only [Reconverge.accepts,graph] at wave
  have inv := Reconverge.invariant wave reach
  rw [full i hi] at inv
  exact inv

#print axioms certify

-- Bypass digest checks. Erase the producer, clobber the mask in
-- the loop, skip its consumers or damage the scalar/vector carries.
def reject (c : Code) (bs : List WidePack.Group) (l : Reconverge.Labels) :=
  let nop := 0xbf800000
  ([20,25,190,222,224,226,231,234,237,290,291,397,1537,1541,1550,1555,1557,
    1637,1638,1639,1640,1646,1653,1659,1660,1662,1663] : List Nat).all
      (fun pc => !accepts (c.set! pc nop) bs l) &&
    !accepts (c.set! 417 0xbe800080) bs l &&
    !accepts (c.set! 417 (0x7e000280 + 2^17*66)) bs l &&
    !accepts (c.set! 417 (0x7e000280 + 2^17*67)) bs l &&
    !accepts c bs (l.set! 1637 .free)

-- The dot kernel reads O in port 1 in 16-byte packets. Stitch a
-- single low/high half to that load across the stream boundary.
def halfWord (v : BitVec 32) (i : Nat) : BitVec 16 :=
  if i = 0 then v.truncate 16 else (v >>> 16).truncate 16

theorem halves (hi lo : BitVec 16) (i : Nat) :
    halfWord (hi ++ lo) i = if i = 0 then lo else hi := by
  unfold halfWord
  split <;> bv_decide

def Handoff (c : Code) (bs : List WidePack.Group) (dot : Array Delta.Inst) :=
  ∀ base h i j, base + 66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
    let z := 2-i/64
    let t := Placement.owner (i%64) j
    let laneD := Wide.owner i + j%64/8
    let p := 2*Wide.stripe i + j/64
    ∃ b r log u, bs = [b] ∧ b.routes[j/8]? = some r ∧
      Active h z t (j/8) (j%2) ∧
      (Wide.run dot h (i/128) laneD).toOption = some log ∧
      (Wide.loadPC p,0,u) ∈ log ∧ (Wide.loadPC (p+8),1,u) ∈ log ∧
      u+16 ≤ 66048 ∧
      address base h z t (j/8) (j%2) = base + u + 2*(j%8) ∧
      (∀ x z' t' k' half, Active x z' t' k' half →
        address base x z' t' k' half = base + u + 2*(j%8) →
        x = h ∧ z' = z ∧ t' = t ∧ k' = j/8 ∧ half = j%2) ∧
      ∀ (regs : Pack.Regs) (cv : Pack.Convert) (mem : Nat → BitVec 16),
        Pack.Sem c regs cv r →
        (∀ half, half < 2 → mem (address base h z t (j/8) half) =
          halfWord (regs r.store r.data) half) →
        mem (base + u + 2*(j%8)) =
          if j%2 = 0 then cv (regs r.left r.x) else cv (regs r.right r.y)

theorem handoff {c bs dot} (ok : Certified c bs) (replayed : Wide.Replayed dot) :
    Handoff c bs dot := by
  obtain ⟨_,g,b,a,_,oneB,_,_,_,_,each⟩ := ok
  intro base h i j mem hh hi hj
  obtain ⟨act,eq,_,unique,_,r,route,pay,_⟩ := each base h i j mem hh hi hj
  obtain ⟨log,u,run,l,r',off,small⟩ := Wide.pairAt replayed hh hi hj
  have loc : target base h i j = base + u + 2*(j%8) := by unfold target; omega
  have addrEq := eq.trans loc
  refine ⟨b,r,log,u,oneB,route,act,run,l,r',small,addrEq,
    fun _ _ _ _ _ ac same => unique _ _ _ _ _ ac (same.trans loc.symm),?_⟩
  intro regs cv m sem stored
  rw [← addrEq,stored (j%2) (by omega),pay.2.2 regs cv sem,halves]

#print axioms handoff

end Hcu.Attention.CausalTail
