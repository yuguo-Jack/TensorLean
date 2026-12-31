import Hcu.Check.CausalGrad

namespace Hcu.Attention.CausalGrid
open Raw CausalGrad

def depsFor (q : Bool) : List CausalTail.Dep :=
  if q then
    [(0,143,6),(0,215,6),(215,1875,544),(0,1971,57),(0,1976,6),(0,1978,6),
     (1977,2081,4),(143,529,0),(2081,2419,52),(2081,2083,52)]
  else
    [(0,165,6),(0,172,6),(0,170,46),(170,2031,560),(172,2027,562),
     (2031,2036,78),(2027,2042,67),(2044,2144,4),(165,746,56),(2144,2654,46)]

def source (q : Bool) (d : CausalTail.Dep) (i : Nat) :=
  i == d.1 || (q && d.2.2 == 6 && d.2.1 ≥ 1976 && i == 1875)

def liveIn (q : Bool) (d : CausalTail.Dep) (i : Nat) :=
  if q && d.2.2 == 6 && d.2.1 ≥ 1976 then (0 < i && i ≤ 145) || (1875 < i && i ≤ d.2.1)
  else if !q && d.2.1 == 2654 && 3908 ≤ i && i ≤ 3934 then true
  else d.1 < i && i ≤ d.2.1

def checked (q : Bool) := CausalTail.Path.valid (source q) (liveIn q) (safe q)

-- Scalar slice only. Each visit starts with the launch ID and lengths,
-- not with an assumed tile ordinal. Unknown sources and opcodes fail.
abbrev File := Array Nat
def get (f : File) (s lit : Nat) : Option Nat := do
  if 128 ≤ s && s ≤ 192 then return s-128
  if s == 193 then return radix-1
  if s == 255 then return lit
  let x ← f[s]?
  guard (x < radix)
  return x

def scalar (f : File) (word : Nat) : Option File := do
  let w := word%radix
  let hi := w/65536
  let d := hi%128
  let tag := hi-d
  let a := w%256
  let b := w/256%256
  guard (d < 104 && ((word ≥ radix) == (b == 255)))
  let x ← get f a 0
  if tag == 0xbe80 && b == 4 then return f.set! d (radix-1-x)
  let y ← get f b (word/radix-1)
  let z ← match tag with
    | 0x8100 => some ((x+y)%radix)
    | 0x8e00 => some ((x <<< (y%32))%radix)
    | 0x8f00 => some (x >>> (y%32))
    | 0x9000 => some ((CausalTail.signed x >>> (y%32)) % (radix : Int)).toNat
    | _ => none
  return f.set! d z

def prefixOps (q : Bool) := if q then [143] else [165]
def otherOps (q : Bool) :=
  if q then [1971,1972,1973,1974,1975,1976,1977,2081]
  else [2036,2038,2040,2041,2042,2043,2044,2144]

def origin (q alt : Bool) (x : Nat) :=
  if q then (if alt then 128 else 0) else 64 * (if alt then 2-x else x)
def width (q : Bool) := if q then 1 else 2

def run (c : Code) (q alt : Bool) (x : Nat) : Option Nat := do
  let mut f := (Array.replicate 104 radix).set! 6 x
  if alt then
    if q then f := f.set! 57 129 else f := (f.set! 67 x).set! 78 129
  for pc in (if alt then otherOps q else prefixOps q) do
    if q && pc == 2081 then guard ((← get f 4 0) != (← get f 6 0))
    if !q && pc == 2036 then guard ((← get f 67 0) != radix-1)
    f ← scalar f (← c[pc]?)
  let r := if q then (if alt then 52 else 0) else (if alt then 46 else 56)
  let m ← get f r 0
  guard (CausalTail.signed m < 129)
  return m

def jumps (c : Code) (g : Sync.Graph) (i j : Nat) :=
  fst c i / 65536 == 0xbf85 && decide (g[i]? = some (.edge (i+1) j))

def guards (c : Code) (g : Sync.Graph) (q : Bool) :=
  if q then
    c[144]? == some 0xbf050051 && jumps c g 145 1971 &&
    c[215]? == some (saveSlot 238 32 6) && c[1875]? == some (loadSlot 238 32 6) &&
    c[1978]? == some 0xbf060604 && jumps c g 1979 3805 &&
    c[2082]? == some 0xbf05345f && jumps c g 2083 3805
  else
    c[166]? == some 0xbf053842 && jumps c g 173 2026 &&
    c[170]? == some (saveSlot 213 48 46) && c[172]? == some (saveSlot 213 50 6) &&
    c[2027]? == some (loadSlot 213 50 67) && c[2031]? == some (loadSlot 213 48 78) &&
    c[2033]? == some 0xbf06c143 && c[2034]? == some 0xbec000c1 && jumps c g 2035 3907 &&
    c[2037]? == some (loadSlot 213 33 2) && c[2039]? == some (loadSlot 213 34 3) &&
    c[2145]? == some 0xbf052e3b && jumps c g 2146 3907

def samples (c : Code) (q : Bool) :=
  [false,true].all fun a => (List.range (width q)).all fun x =>
    decide (run c q a x = some (origin q a x))

def cut (q : Bool) := if q then 1971 else 2026
def separated (g : Sync.Graph) (mid : Nat) :=
  (List.range g.size).all fun i =>
    decide (i < mid) || Exec.Targets (fun j => decide (mid ≤ j)) g[i]!

-- PCs in Arrive are listed most recent first. A visit on the
-- earlier side cannot have passed any PC on the later side.
theorem noReturn {g mid} (ok : separated g mid = true) {i xs}
    (arr : WidePack.Arrive g i xs) (h : i < mid) : ∀ j ∈ xs, j < mid := by
  simp only [separated,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at ok
  induction arr with
  | start => simp
  | @next i j n xs prior node edge ih =>
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have hi : i < mid := by
      rcases ok i lt with good|good
      · exact good
      rw [getElem!_pos g i lt,eq] at good
      cases n with
      | halt => contradiction
      | barrier k =>
        change j = k at edge
        have := of_decide_eq_true good
        omega
      | edge k m =>
        change j = k ∨ j = m at edge
        simp only [Exec.Targets,Bool.and_eq_true,decide_eq_true_eq] at good
        omega
    intro k hk
    rcases List.mem_cons.mp hk with rfl|p
    · exact hi
    · exact ih hi k p

def accepts (c : Code) (q : Bool) :=
  samples c q && (Sync.graph c).any fun g =>
    guards c g q && (depsFor q).all (checked q c g) && separated g (cut q)

def rejects (c : Code) (q : Bool) :=
  (prefixOps q ++ otherOps q).all (fun i => !samples (c.set! i 0xbf800000) q) &&
  (Sync.graph c).any fun g =>
    (if q then [144,145,215,1875,1978,1979,2082,2083] else [166,170,172,173,
      2027,2031,2033,2035,2145,2146]).all fun i => !guards (c.set! i 0xbf800000) g q

-- For a fixed gradient tensor, x and y name the workgroup. The third
-- grid dimension is one. Two different passes of a group need not be
-- disjoint; DRF requires separating different threads/blocks.
structure Write where
  x : Nat
  y : Nat
  alt : Bool
  second : Bool
  tid : Nat
  k : Nat
  half : Nat
  deriving DecidableEq, Repr

def groupIndex (w : Write) := 2*w.alt.toNat+w.second.toNat
def visit (q : Bool) (w : Write) : Site := ⟨q,w.alt,w.second⟩
def blockRow (q : Bool) (w : Write) := origin q w.alt w.x + bias (visit q w)
def row (q : Bool) (w : Write) := blockRow q w + CausalTail.row w.tid
def col (w : Write) := 8*w.k + 2*CausalTail.lane w.tid + w.half

-- v selects the V tensor on the KV launch. In Q the second group
-- represents the upper rows and is not a different tensor.
def Active (q v : Bool) (w : Write) :=
  w.x < width q ∧ w.y < 2 ∧ w.tid < 256 ∧ w.k < 16 ∧ w.half < 2 ∧
  (q = true ∨ w.second = v) ∧ row q w < 129

def loc (q : Bool) (base : Nat) (w : Write) :=
  slotAddress (visit q w) base w.y (origin q w.alt w.x) w.tid w.k w.half

def owner (q v : Bool) (h i j : Nat) : Write :=
  ⟨if q then 0 else i/64%2,h,128 ≤ i,if q then decide (64 ≤ i%128) else v,
    Placement.owner (i%64) j,j/8,j%2⟩

def middle (q : Bool) (i : Nat) := q = false ∧ 64 ≤ i ∧ i < 128

theorem address (q : Bool) (base : Nat) (w : Write) :
    loc q base w = CausalTail.target base w.y (row q w) (col w) := by
  unfold loc slotAddress pointer localRow CausalTail.target row blockRow col
  omega

theorem chosen {h i j : Nat} (q v : Bool) (hh : h < 2) (hi : i < 129) (hj : j < 128) :
    Active q v (owner q v h i j) ∧ row q (owner q v h i j) = i ∧ col (owner q v h i j) = j := by
  have small : Placement.owner (i%64) j < 256 := by unfold Placement.owner; omega
  have rem : CausalTail.row (Placement.owner (i%64) j) = i%64 := by
    unfold CausalTail.row Placement.owner
    omega
  have r : row q (owner q v h i j) = i := by
    cases q <;> cases v <;>
      simp only [row,owner,rem,blockRow,visit,bias,origin,Bool.false_eq_true,↓reduceIte,
        Bool.false_and,Bool.true_and,decide_eq_true_eq] <;> (repeat' split) <;> omega
  refine ⟨?_,r,?_⟩
  · unfold Active; rw [r]
    cases q <;> simp [width,owner] <;> omega
  · simp only [col,owner,CausalTail.lane,Placement.owner]
    omega

theorem inverse {q v w} (act : Active q v w) :
    let t := owner q v w.y (row q w) (col w)
    w = t ∨ (middle q (row q w) ∧ w = {t with alt := true}) := by
  obtain ⟨hx,hy,ht,hk,hb,port,r⟩ := act
  have layout : CausalTail.row w.tid < 64 := by unfold CausalTail.row; omega
  have low : row q w % 64 = CausalTail.row w.tid := by
    unfold row blockRow visit origin bias
    (repeat' split) <;> omega
  have thread : Placement.owner (row q w%64) (col w) = w.tid := by
    rw [low]
    unfold Placement.owner col CausalTail.row CausalTail.lane
    omega
  have slot : col w/8 = w.k ∧ col w%2 = w.half := by unfold col CausalTail.lane; omega
  dsimp only [owner]
  rw [thread,slot.1,slot.2]
  cases w with
  | mk x y a s t k d =>
    cases q <;> cases a <;> cases s <;>
      simp only [width,middle,row,blockRow,visit,bias,origin,Bool.false_eq_true,↓reduceIte,
        Bool.false_and,Bool.true_and,Write.mk.injEq] at hx port layout r ⊢ <;>
      simp_all only [false_or,true_or,true_and,and_true,false_and] <;>
      (repeat' split) <;> simp_all <;> omega

theorem exactly {base h i j : Nat} (q v : Bool) (w : Write)
    (hh : h < 2) (hi : i < 129) (hj : j < 128) :
    Active q v w ∧ loc q base w = CausalTail.target base h i j ↔
      w = owner q v h i j ∨ (middle q i ∧ w = {owner q v h i j with alt := true}) := by
  rw [address]
  constructor
  · rintro ⟨ac,eq⟩
    have inv := inverse ac
    obtain ⟨_,hy,_,hk,hb,_,r⟩ := ac
    have b : col w < 128 := by unfold col CausalTail.lane; omega
    unfold CausalTail.target at eq
    have r' : row q w = i := by omega
    have y' : w.y = h := by omega
    have j' : col w = j := by omega
    simpa only [r',y',j'] using inv
  have ch := chosen q v hh hi hj
  rintro (rfl|⟨⟨rfl,lo,lt⟩,rfl⟩)
  · rw [ch.2.1,ch.2.2]; exact ⟨ch.1,rfl⟩
  have same : row false {owner false v h i j with alt := true} =
      row false (owner false v h i j) := by
    simp only [row,blockRow,origin,bias,visit,owner,Bool.false_eq_true,↓reduceIte,Bool.false_and,
      decide_eq_true_eq]
    split <;> omega
  rw [same,ch.2.1]
  exact ⟨⟨ch.1.1,ch.1.2.1,ch.1.2.2.1,ch.1.2.2.2.1,ch.1.2.2.2.2.1,
    ch.1.2.2.2.2.2.1,by rw [same,ch.2.1]; exact hi⟩,congrArg (CausalTail.target base h i) ch.2.2⟩

def last (q v : Bool) (h i j : Nat) :=
  let w := owner q v h i j
  if !q && 64 ≤ i && i < 128 then {w with alt := true} else w

def SameThread (w u : Write) :=
  w.x = u.x ∧ w.y = u.y ∧ w.tid = u.tid

-- Any interleaving that respects the order of the two visits by
-- one thread. No relative timing constraint across distinct threads.
def Ordered (q v : Bool) (stamp : Write → Nat) :=
  ∀ w, Active q v w → w.alt = false → Active q v {w with alt := true} →
    stamp w < stamp {w with alt := true}

def Hits (q v : Bool) (base h i j : Nat) (w : Write) :=
  Active q v w ∧ loc q base w = CausalTail.target base h i j

theorem latest {base h i j : Nat} (q v : Bool) (stamp : Write → Nat)
    (order : Ordered q v stamp) (hh : h < 2) (hi : i < 129) (hj : j < 128) :
    Hits q v base h i j (last q v h i j) ∧
    ∀ w, Hits q v base h i j w → SameThread w (last q v h i j) ∧
      (w = last q v h i j ∨ stamp w < stamp (last q v h i j)) := by
  unfold last
  simp only [Hits,exactly q v _ hh hi hj]
  by_cases mid : middle q i
  · have cond : (!q && 64 ≤ i && i < 128) = true := by
      obtain ⟨rfl,l,u⟩ := mid
      simp [l,u]
    simp only [cond,↓reduceIte]
    refine ⟨.inr ⟨mid,trivial⟩,?_⟩
    rintro _ (rfl|⟨_,rfl⟩)
    · refine ⟨⟨rfl,rfl,rfl⟩,.inr (order _ (chosen q v hh hi hj).1 ?_ ?_)⟩
      · simp [owner,show ¬128 ≤ i by have := mid.2.2; omega]
      · exact ((exactly (base:=base) q v _ hh hi hj).mpr (.inr ⟨mid,rfl⟩)).1
    exact ⟨⟨rfl,rfl,rfl⟩,.inl rfl⟩
  · have cond : (!q && 64 ≤ i && i < 128) = false := by
      unfold middle at mid
      cases q <;> simp_all <;> omega
    simp only [cond,Bool.false_eq_true,↓reduceIte,mid,false_and,or_false]
    refine ⟨trivial,?_⟩
    rintro _ rfl
    exact ⟨⟨rfl,rfl,rfl⟩,.inl rfl⟩

theorem disjoint {q v w u base byte byte'} (a : Active q v w) (b : Active q v u)
    (hw : byte < 2) (hu : byte' < 2)
    (eq : loc q base w + byte = loc q base u + byte') :
    SameThread w u ∧ w.k = u.k ∧ w.half = u.half ∧ byte = byte' := by
  have inv1 := inverse a
  have inv2 := inverse b
  obtain ⟨_,hy,_,hk,hb,_,ri⟩ := a
  obtain ⟨_,hy',_,hk',hb',_,ri'⟩ := b
  have wj : col w < 128 := by unfold col CausalTail.lane; omega
  have uj : col u < 128 := by unfold col CausalTail.lane; omega
  rw [address,address] at eq
  unfold CausalTail.target at eq
  have h : w.y = u.y := by omega
  have r : row q w = row q u := by omega
  have j : col w = col u := by omega
  have off : byte = byte' := by omega
  rw [h,r,j] at inv1
  generalize owner q v u.y (row q u) (col u) = common at inv1 inv2
  rcases inv1 with a|⟨_,a⟩ <;> rcases inv2 with b|⟨_,b⟩ <;>
    rw [a,b] <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,off⟩

theorem passClock (q v : Bool) : Ordered q v (fun w => w.alt.toNat) := by
  intro w _ eq _
  simp [eq]

def Binding (c : Code) (bs : List WidePack.Group) (q : Bool) :=
  ∀ v w base, Active q v w → base+66048 ≤ 2^64 →
    let m := origin q w.alt w.x
    let s := visit q w
    run c q w.alt w.x = some m ∧
    loc q base w + 2 ≤ base+66048 ∧
    ∃ b p a cmpRow, bs[groupIndex w]? = some b ∧ b.routes[w.k]? = some p ∧
      CausalGrad.replay c s = some a ∧ maskRow c s = some cmpRow ∧
      c[p.store]? = some (two (0xdc708000+16*w.k) (0x7f0000+256*p.data+dst s)) ∧
      Pack.Payload c p ∧ WidePack.Unchanged c (first s) p.store (dst s) ∧
      WidePack.Unchanged c (first s) p.store (dst s+1) ∧
      ∀ e, CausalGrad.Inputs e s base w.y m w.tid →
        laneEnabled e cmpRow m = true ∧ Address.Holds e a (pointer s base w.y m w.tid)

def domain (c : Code) (q : Bool) :=
  ∀ a x, x < width q → run c q a x = some (origin q a x)

theorem binding {c q bs} (arms : CausalGrad.Certified c q bs) (grid : domain c q) :
    Binding c bs q := by
  obtain ⟨_,g,_,_,_,_,arm⟩ := arms
  intro v w base active mem m s
  obtain ⟨hx,hy,ht,hk,hb,_,live⟩ := active
  have key : groupIndex w < 4 ∧ site q (groupIndex w) = s := by
    unfold s visit groupIndex site
    cases w.alt <;> cases w.second <;> exact ⟨by decide,rfl⟩
  have small : m + localRow s w.tid < 129 := by
    unfold row blockRow at live
    unfold localRow
    rw [← Nat.add_assoc]
    exact live
  have localLt : CausalTail.row w.tid < 64 := by unfold CausalTail.row; omega
  have column : col w < 128 := by unfold col CausalTail.lane; omega
  have eq : Placement.owner (CausalTail.row w.tid) (col w) = w.tid ∧
      col w/8 = w.k ∧ col w%2 = w.half := by
    unfold col CausalTail.lane CausalTail.row Placement.owner
    omega
  obtain ⟨b,hb',_,located⟩ := arm (groupIndex w) key.1
  rw [key.2] at located
  obtain ⟨a,cmpRow,raw,mask,_,addr,each⟩ := located
  have slots := each base w.y m (CausalTail.row w.tid) (col w) mem hy localLt column
    (by unfold localRow at small; omega)
  dsimp only at slots
  rw [eq.1,eq.2.1,eq.2.2] at slots
  obtain ⟨_,_,_,range,_,p,route,pay,word,ua,ub,_⟩ := slots
  refine ⟨grid _ _ hx,range,b,p,a,cmpRow,hb',route,raw,mask,word,pay,ua,ub,?_⟩
  intro e inp
  obtain ⟨iff,ph⟩ := addr e base w.y m w.tid inp mem hy (by omega) ht
  exact ⟨iff.mpr small,ph (iff.mpr small)⟩

def Stores (bs : List WidePack.Group) (w : Write) (i : Nat) :=
  ∃ b p, bs[groupIndex w]? = some b ∧ b.routes[w.k]? = some p ∧ i = p.store

theorem phase {c q bs w i} (arms : CausalGrad.Certified c q bs) (st : Stores bs w i) :
    (i < cut q ↔ w.alt = false) := by
  obtain ⟨_,g,_,_,_,_,armOK⟩ := arms
  obtain ⟨b,p,h,rp,rfl⟩ := st
  have key : groupIndex w < 4 ∧ site q (groupIndex w) = visit q w := by
    unfold visit groupIndex site
    cases w.alt <;> cases w.second <;> exact ⟨by decide,rfl⟩
  obtain ⟨b',h',a,_⟩ := armOK _ key.1
  rw [h] at h'
  cases h'
  rw [key.2] at a
  simp only [arm,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  have lim := a.2 p (by
    obtain ⟨lt,e⟩ := getElem?_eq_some_iff.mp rp
    exact List.mem_iff_getElem.mpr ⟨w.k,by simpa using lt,by simpa using e⟩)
  cases q <;> cases ha : w.alt <;> cases hs : w.second <;>
    simp [cut,visit,gate,stop,ha,hs] at lim ⊢ <;> omega

def NoReturn (g : Sync.Graph) (bs : List WidePack.Group) :=
  ∀ w u i j xs, Stores bs w i → Stores bs u j → w.alt = false → u.alt = true →
    WidePack.Arrive g i xs → j ∉ xs

theorem forward {c q bs g} (arms : CausalGrad.Certified c q bs)
    (ok : separated g (cut q) = true) : NoReturn g bs := by
  intro w u i j xs a b ha hb arr mem
  have late := (phase arms b).mp (noReturn ok arr ((phase arms a).mpr ha) j mem)
  simp [hb] at late

def Certified (c : Code) (q : Bool) (bs : List WidePack.Group) :=
  (∃ g, Sync.graph c = some g ∧ NoReturn g bs ∧ guards c g q = true ∧
    ∀ d ∈ depsFor q, CausalTail.Path.Reaching (source q) (safe q) c g d) ∧
  domain c q ∧ Binding c bs q ∧
  (∀ v w u base b d, Active q v w → Active q v u → b < 2 → d < 2 →
    loc q base w + b = loc q base u + d → SameThread w u ∧ w.k = u.k ∧
      w.half = u.half ∧ b = d) ∧
  ∀ v base h i j, h < 2 → i < 129 → j < 128 →
    (∀ w, Hits q v base h i j w ↔ w = owner q v h i j ∨
      (middle q i ∧ w = {owner q v h i j with alt := true})) ∧
    ∀ stamp, Ordered q v stamp →
      Hits q v base h i j (last q v h i j) ∧
      ∀ w, Hits q v base h i j w → SameThread w (last q v h i j) ∧
        (w = last q v h i j ∨ stamp w < stamp (last q v h i j))

theorem certify {c q bs} (ok : accepts c q = true) (arms : CausalGrad.Certified c q bs) :
    Certified c q bs := by
  obtain ⟨g,graph⟩ : ∃ g, Sync.graph c = some g := by
    obtain ⟨_,g,h,_⟩ := arms
    exact ⟨g,h⟩
  simp only [accepts,samples,Bool.and_eq_true,List.all_eq_true,graph,Option.any_some,
    List.mem_range,decide_eq_true_eq] at ok
  have dom : domain c q := by
    intro a x hx
    exact ok.1 a (by cases a <;> simp) x hx
  exact ⟨⟨g,graph,forward arms ok.2.2,ok.2.1.1,fun d hd => CausalTail.Path.reaching _ _ _ (ok.2.1.2 d hd)⟩,
    dom,binding arms dom,fun _ _ _ _ _ _ => disjoint,fun v _ _ _ _ hh hi hj =>
      ⟨fun w => exactly q v w hh hi hj,fun t ord => latest q v t ord hh hi hj⟩⟩

#print axioms certify

end Hcu.Attention.CausalGrid
