import Hcu.Check.GridMemory

namespace Hcu.Contiguous.GridScale
open Attention Raw Entry Dispatch

-- Only project the registers consumed by PCs 1453..1481, leaving every
-- other scalar unreadable. The K loop cannot pass a stale carry into
-- this program: every ADDC is paired with an immediately preceding ADD.
def live := [2,3,4,20,21,92,93,94,95,96,98,99]

def seed (f : Entry.File) : Entry.File :=
  live.foldl (fun z r => {z with s := z.s.set! r f.s[r]!}) {}

def untouched (word : Nat) :=
  let hi := word/65536
  let dst := hi%128
  let op := hi-dst
  if [0xbf00,0xbf04,0xbf05,0xbf06,0xbf09,0xbf0b,0xbf81,0xbf82,0xbf84,
      0xbf85,0xbf8a,0xbf8c,0xbf8f,0xd9fe,0xe05c,0xe05d,0xffd4].contains hi then true
  else if word/2^25 == 63 && word/512%256 == 1 then true
  else if op == 0xb400 || op == 0xb500 then true
  else if word == 0xbe801d44 || word == 0xbec41c00 then true
  else if op == 0x8e80 then !(live.contains dst || live.contains (dst+1))
  else if op == 0xbe80 then [0,2].contains (word/256%256) && !live.contains dst
  else [0x8000,0x8080,0x8200,0x8280,0x8500,0x8600,0x8f00,0x9200,0x9600].contains op &&
    !live.contains dst

def fixes (c : Code) := (List.range' 474 (1447-474)).all fun i => untouched (fst c i)

theorem unchanged {c : Code} (h : fixes c = true) (xs : List Nat)
    (bound : ∀ i ∈ xs, 474 ≤ i ∧ i < 1447) (state : List Nat → Entry.File)
    (frame : ∀ i ys, untouched (fst c i) = true → seed (state (i::ys)) = seed (state ys)) :
    seed (state xs) = seed (state []) := by
  simp only [fixes,List.all_eq_true,List.mem_range'_1] at h
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [frame _ _ (h i (bound i (by simp)))]
    exact ih fun j hj => bound j (List.mem_cons_of_mem i hj)

def descriptors (c : Code) (f : Entry.File) : Option Entry.File := do
  let mut z := seed f
  for i in [1453:1482] do
    z ← scalar z false 0 (← c[i]?)
  return z

-- Dword offset within a BUFFER resource. Limit is exclusive in bytes.
def dword (f : Entry.File) (r off : Nat) : Option Nat := do
  let base ← Entry.pair f r
  let size ← rd f (r+2)
  guard (off%4 == 0 && off+4 ≤ size && (← rd f (r+3)) == 0x20000)
  guard (base+off+4 ≤ 2^64)
  return base+off

def record (z : Entry.File) (m b e : Nat) :=
  let x := Dispatch.x m b
  let y := Dispatch.y m b
  Entry.pair z 44 == some (scaleA+4*(4096*e+256*x)) &&
  rd z 46 == some (4*(4096-256*x)) && rd z 47 == some 0x20000 &&
  Entry.pair z 48 == some (scaleB+1024*y) &&
  rd z 50 == some (4*(256*m-256*y)) && rd z 51 == some 0x20000 &&
  Entry.pair z 52 == some (Entry.layout+1024*y) &&
  rd z 54 == some (4*(256*m-256*y)) && rd z 55 == some 0x20000

-- For each of the eight waves loading the three metadata streams.
def inspectWave (c : Code) (g : Sync.Graph) (ext : Bool) (m b w e : Nat) :=
  (run c g ext m b w e).toOption.any fun f =>
    (descriptors c f).any fun z => record z m b e

def mzero (c : Code) (w : Nat) :=
  (ALU.run c (64*w) [(1447,1452)]).any fun f =>
    f[256+252]! == some (ALU.val (256*w))

def check (c : Code) := fixes c && (List.range 8).all (mzero c) &&
  (graph c).any fun g => Entry.heights.all fun m => [false,true].all fun ext =>
    (List.range (16*m)).all fun b => (List.range 8).all fun w =>
      (List.range 4).all (inspectWave c g ext m b w)

-- LDS address written by a wave64 load with one 4-byte item per lane.
def place (stream tid : Nat) := 4096*stream + 256*(tid/64) + 4*(tid%64)

theorem unique {s t a b x y : Nat} (ht : t < 512) (hb : b < 512)
    (hx : x < 4) (hy : y < 4) (eq : place s t+x = place a b+y) :
    s = a ∧ t = b ∧ x = y := by
  unfold place at eq
  omega

def rowSlot (r : Nat) := r%4 + 4*(r/64)

theorem locations {t r : Nat} (ht : t < 512) (hr : r < 128) :
    let i := Interior.idx t r
    let j := Interior.col t r
    i < 256 ∧ j < 256 ∧ rowSlot r < 8 ∧
    place 0 j = 4*(t%16) + 64*(r%64/4) ∧
    place 1 i = 4096 + 4*(t%64/16+32*(t/64)) + 16*rowSlot r ∧
    place 2 i = 8192 + 4*(t%64/16+32*(t/64)) + 16*rowSlot r := by
  simp only [place,Interior.idx,Interior.col,rowSlot]
  omega

theorem wordRead {z r p lim off goal}
    (a : Entry.pair z r = some p) (b : rd z (r+2) = some lim) (d : rd z (r+3) = some 0x20000)
    (aligned : off%4 = 0) (range : off+4 ≤ lim) (bound : p+off+4 ≤ 2^64)
    (addr : p+off = goal) : dword z r off = some goal := by
  have hi : p+off ≤ 18446744073709551612 := by omega
  simp [dword,a,b,d,guard,aligned,range,hi,← addr]

theorem loaded {z : Entry.File} {m b e i j : Nat} (verified : record z m b e = true)
    (hi : i < 256*m) (hj : j < 4096) (hm : m ≤ 11) (he : e < 4)
    (x : Dispatch.x m b = j/256) (y : Dispatch.y m b = i/256) :
    dword z 44 (4*(j%256)) = some (scaleA+4*(4096*e+j)) ∧
    dword z 48 (4*(i%256)) = some (scaleB+4*i) ∧
    dword z 52 (4*(i%256)) = some (Entry.layout+4*i) := by
  simp only [record,Bool.and_eq_true,beq_iff_eq,x,y] at verified
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,la⟩,fa⟩,d⟩,ld⟩,fd⟩,p⟩,lp⟩,fp⟩ := verified
  refine ⟨wordRead a la fa ?_ ?_ ?_ ?_,wordRead d ld fd ?_ ?_ ?_ ?_,wordRead p lp fp ?_ ?_ ?_ ?_⟩
  all_goals first | omega | (simp only [scaleA,scaleB,Entry.layout]; omega)

#print axioms loaded

-- Decode the row predicate and the two source slots of V_CNDMASK.
-- A different comparison constant must not silently use the -1 rule.
def choose {α : Type} (c : Code) (n label : Nat) (v zero : α) : Option α :=
  if n < 8 ∧ c[1539+2*n]? = some (two 0xd0ca0032 (0x183b0+n)) ∧
      c[1540+2*n]? = some (two (0xd10000a8+n) (0xc901a8+n)) then
    some (if label = 0xffffffff then zero else v)
  else none

theorem selected {c : Code} (ok : Feed.check c = true) {n : Nat} (hn : n < 8)
    {α : Type} (label : Nat) (v zero : α) :
    choose c n label v zero = some (if label = 0xffffffff then zero else v) := by
  simp only [Feed.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have site := ok.1.1.2 n hn
  simp only [Feed.masks,Bool.and_eq_true,beq_iff_eq] at site
  exact ite_eq_left (And.intro hn (And.intro site.1.2 site.2))

variable {c : Code} {g : Sync.Graph} {ext : Bool} {m b w i j : Nat} {rows : Nat → Nat}

def addresses (c : Code) (g : Sync.Graph) (ext : Bool) (m b : Nat)
    (rows : Nat → Nat) (t : Nat) : Option (Nat × Nat × Nat) := do
  let f ← (runWith c g ext m b (t/64) (memory m rows)).toOption
  let z ← descriptors c f
  let a ← ALU.tail c t
  let x ← (a[506]!).bind ALU.Expr.const
  let y ← (a[507]!).bind ALU.Expr.const
  return (← dword z 44 x,← dword z 48 y,← dword z 52 y)

def supplies (c : Code) (g : Sync.Graph) (ext : Bool) (m b : Nat)
    (rows : Nat → Nat) (i j : Nat) : Option (Nat × Nat × Nat) := do
  let (x,_,_) ← addresses c g ext m b rows (j%256)
  let (_,y,p) ← addresses c g ext m b rows (i%256)
  return (x,y,p)

def factors {α : Type} (c : Code) (g : Sync.Graph) (ext : Bool) (m i j : Nat)
    (rows : Nat → Nat) (sa : Nat → Nat → α) (sb : Nat → α) (zero : α) : Option (α × α) := do
  let (b,_,r) := writer m i j
  let (x,y,p) ← supplies c g ext m b rows i j
  guard (scaleA ≤ x ∧ x+4 ≤ scaleA+4*4*4096 ∧ x%4 = 0)
  guard (scaleB ≤ y ∧ y+4 ≤ scaleB+4*256*m ∧ y%4 = 0)
  let a := (x-scaleA)/4
  let label ← memory m rows p
  let b ← choose c (rowSlot r) label (sb ((y-scaleB)/4)) zero
  return (sa (a/4096) (a%4096),b)

def Ready (c : Code) (g : Sync.Graph) :=
  ∀ m, m ∈ Entry.heights → ∀ ext b w e, b < 16*m → w < 8 → e < 4 → inspectWave c g ext m b w e = true

theorem ready (ok : check c = true) (eq : graph c = some g) :
    fixes c = true ∧ (∀ w, w < 8 → mzero c w = true) ∧ Ready c g := by
  simp only [check,eq,Option.any_some,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  exact ⟨ok.1.1,ok.1.2,fun m hm ext b w e hb hw he =>
    ok.2 m hm ext (by cases ext <;> simp) b hb w hw e he⟩

def Offsets (c : Code) (t : Nat) :=
  ∃ v, ALU.tail c t = some v ∧
    v[506]! = some (ALU.val (4*(t%256))) ∧
    v[507]! = some (ALU.val (4*(t%256))) ∧
    v[509]! = some (ALU.val (4*(t%16))) ∧
    v[508]! = some (ALU.val (4096+4*(t%64/16+32*(t/64)))) ∧
    v[510]! = some (ALU.val (8192+4*(t%64/16+32*(t/64))))

theorem offsets (ok : Feed.Aligned c) (t : Nat) (ht : t < 512) : Offsets c t := by
  have a := ok.1 t (by omega)
  simp only [Feed.projection,Option.any_eq_true,show ¬t ≥ 512 by omega,↓reduceIte,
    Bool.and_eq_true,Feed.same,decide_eq_true_eq] at a
  obtain ⟨_,_,_,z,hz,⟨⟨⟨⟨x,y⟩,p⟩,q⟩,r⟩⟩ := a
  exact ⟨z,hz,x,y,p,q,r⟩

def leaders (c : Code) (w : Nat) :=
  ∃ f, ALU.run c (64*w) [(1447,1452)] = some f ∧
    f[508]! = some (ALU.val (256*w)) ∧
    ∀ v : Estimates, v 0 = 256*w → readFirst (-1) v = some (256*w)

theorem leader {w} (ok : mzero c w = true) : leaders c w := by
  simp only [mzero,Option.any_eq_true,beq_iff_eq] at ok
  obtain ⟨f,h,x⟩ := ok
  exact ⟨f,h,x,fun v hv => by rw [first,hv]⟩

-- Tie every producer lane to the same table read as the dot operands.
theorem packet (ok : Ready c g) (aligned : Feed.Aligned c) (hm : m ∈ Entry.heights)
    (tbl : FromTable c g ext m i j rows) (hi : i < 256*m) (hj : j < 4096)
    (he : rows (i/256*256) < 4) (t : Nat) (ht : t < 512) :
    let b := block m (i/256) (j/256)
    addresses c g ext m b rows t =
      some (scaleA+4*(4096*rows (i/256*256)+(256*(j/256)+t%256)),
        scaleB+4*(256*(i/256)+t%256),Entry.layout+4*(256*(i/256)+t%256)) := by
  intro b
  obtain ⟨hb,hx,hy⟩ := onto (m:=m) (i:=i/256) (j:=j/256) (by omega) (by omega)
  obtain ⟨f,runF,pre,_⟩ := tbl (t/64) (by omega)
  have test := ok m hm ext b (t/64) _ hb (by omega) he
  simp only [inspectWave,b,pre.1,Except.toOption,Option.any_some,Option.any_eq_true] at test
  obtain ⟨z,desc,hz⟩ := test
  have small := (Entry.bounds hm).2
  have addr := loaded (i:=256*(i/256)+t%256) (j:=256*(j/256)+t%256)
    hz (by omega) (by omega) small he (by omega) (by omega)
  rw [show (256*(j/256)+t%256)%256 = t%256 by omega,
      show (256*(i/256)+t%256)%256 = t%256 by omega] at addr
  obtain ⟨v,tail,x,y,_⟩ := offsets aligned t ht
  have num : (ALU.val (4*(t%256))).const = some (4*(t%256)) := rfl
  simp only [addresses,b,runF,Except.toOption,Option.bind_eq_bind,Option.bind_some,desc,tail,
    x,y,num,addr.1,addr.2.1,addr.2.2,Option.pure_def]

def Cell (c : Code) (g : Sync.Graph) (ext : Bool) (m i j : Nat) (rows : Nat → Nat) :=
  let (b,t,r) := writer m i j
  let e := rows (i/256*256)
  let d := rowSlot r
  Offsets c t ∧
  place 0 (j%256) = 4*(t%16)+64*(r%64/4) ∧
  place 1 (i%256) = 4096+4*(t%64/16+32*(t/64))+16*d ∧
  place 2 (i%256) = 8192+4*(t%64/16+32*(t/64))+16*d ∧
  Feed.scales c (r%64/4) = true ∧ Feed.masks c d = true ∧
  Feed.epilogue c (r/2) = true ∧
  supplies c g ext m b rows i j =
    some (scaleA+4*(4096*e+j),scaleB+4*i,Entry.layout+4*i) ∧
  ∀ (α : Type) (sa : Nat → Nat → α) (sb : Nat → α) zero,
    factors c g ext m i j rows sa sb zero =
      some (sa e j,if rows i = 0xffffffff then zero else sb i)

theorem cell (ok : Ready c g) (tile : Feed.Tile c 64) (hm : m ∈ Entry.heights)
    (tbl : FromTable c g ext m i j rows) (hi : i < 256*m) (hj : j < 4096)
    (he : rows (i/256*256) < 4) : Cell c g ext m i j rows := by
  let b := block m (i/256) (j/256)
  let t := Interior.owner (i%256) (j%256)
  let r := Interior.source (i%256) (j%256)
  let e := rows (i/256*256)
  obtain ⟨ht,hr,ix,jx⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  have align := tile.2.2.1
  obtain ⟨_,_,slot,p0,p1,p2⟩ := locations ht hr
  rw [jx] at p0
  rw [ix] at p1 p2
  have check := tile.2.2.2.1
  have feed := check
  simp only [Feed.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at feed
  have prod := packet ok align hm tbl hi hj he
  have mapped : supplies c g ext m b rows i j =
      some (scaleA+4*(4096*e+j),scaleB+4*i,Entry.layout+4*i) := by
    simp only [supplies,b,prod (j%256) (by omega),prod (i%256) (by omega),Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,Nat.mod_mod,Nat.div_add_mod,e]
  refine ⟨offsets align t ht,p0,p1,p2,feed.1.2 _ (by omega),feed.1.1.2 _ slot,?_,mapped,?_⟩
  · have use := feed.2 0 (by decide) 0 (by decide) _ hr 0 (by decide)
    simp only [Feed.fetches,Bool.and_eq_true] at use
    exact use.2
  intro α sa sb zero
  have n := readRow rows hi
  have key : (scaleA+4*(4096*e+j)-scaleA)/4/4096 = e := by omega
  have col : (scaleA+4*(4096*e+j)-scaleA)/4%4096 = j := by omega
  have row : (scaleB+4*i-scaleB)/4 = i := by omega
  change supplies c g ext m (block m (i/256) (j/256)) rows i j = _ at mapped
  have validA : (scaleA ≤ scaleA+4*(4096*e+j) ∧ scaleA+4*(4096*e+j)+4 ≤ scaleA+4*4*4096 ∧
      (scaleA+4*(4096*e+j))%4 = 0) := by unfold scaleA e; omega
  have validB : (scaleB ≤ scaleB+4*i ∧ scaleB+4*i+4 ≤ scaleB+4*256*m ∧
      (scaleB+4*i)%4 = 0) := by unfold scaleB; omega
  simp only [factors,writer,mapped,Option.bind_eq_bind,Option.bind_some,n,selected check slot,
    guard,validA,validB,Option.pure_def,key,col,row]
  rfl

def Certified (c : Code) :=
  fixes c = true ∧ (∀ w, w < 8 → leaders c w) ∧
  ∃ g, graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ ext i j (rows : Nat → Nat),
    i < 256*m → j < 4096 → rows (i/256*256) < 4 →
      FromTable c g ext m i j rows ∧
      Entry.Cell c g ext m (rows (i/256*256)) i j ∧ Cell c g ext m i j rows

theorem certify (ok : check c = true) (entry : Whole c) : Certified c := by
  obtain ⟨g,hg,all⟩ := reading entry
  obtain ⟨fix,leaders,h⟩ := ready ok hg
  refine ⟨fix,fun w hw => leader (leaders w hw),g,hg,?_⟩
  intro m hm ext i j rows hi hj he
  obtain ⟨tbl,value⟩ := all m hm ext i j rows hi hj he
  exact ⟨tbl,value,cell h entry.1.2.1 hm tbl hi hj he⟩

#print axioms unchanged
#print axioms certify

-- Bypass fixed image comparisons. Distinct tags distinguish the expert
-- dimension of the scale from a row validity test at the end of the K loop.
def probe (c : Code) (label : Nat) : Option (Nat × Nat) := do
  let g ← graph c
  factors c g true 1 128 17 (fun i => if i < 128 then 0 else label)
    (fun e j => 10000*e+j) (fun i => 100000+i) 0

def edits (c : Code) :=
  let moved := c.set! 227 (two 0xe0501200 0x800bfa0a)
  probe c 0 == some (17,100128) &&
  probe c 1 == some (17,100128) &&
  probe c 0xffffffff == some (17,0) &&
  probe moved 1 == some (10017,100128) &&
  probe (moved.set! 1454 0x92400414) 1 == some (17,100128) &&
  probe (c.set! 1461 0x822d415f) 1 == none &&
  probe (c.set! 1473 0x8231415d) 1 == none &&
  probe (c.set! 1478 0x8235415f) 1 == none &&
  probe (c.set! 1539 (two 0xd0ca0032 0x181b0)) 0xffffffff == none &&
  probe (c.set! 1540 0xbf800000) 0xffffffff == none &&
  !mzero (c.set! 1451 0x25f9ec81) 1 &&
  !fixes (c.set! 499 0x8060652c)

-- Isolate the scale choice with identical unit token and weight data.
-- Products of the tags are positive integers at most 127*17. Multiplying
-- by 4096 changes only the exponent. Encode that normal fp32 value and
-- use the output packer's tie-to-even rule before comparing experts.
def ws (e j : Nat) := 1 + j%31 + 32*e
def xs (i : Nat) := 1 + i%17

def scaledWord (a b : Nat) :=
  let v := a*b
  let exp := v.log2
  let bits := (127+12+exp)*2^23 + (v-2^exp)*2^(23-exp)
  Interior.pack bits false

def separated := (List.range 4).all fun e => (List.range 4).all fun d =>
  (List.range 17).all fun i => (List.range 31).all fun j =>
    (scaledWord (ws e j) (xs i) == scaledWord (ws d j) (xs i)) == (e == d)

theorem distinct (ok : separated = true) (e d i j : Nat) (he : e < 4) (hd : d < 4) :
    scaledWord (ws e j) (xs i) = scaledWord (ws d j) (xs i) ↔ e = d := by
  simp only [separated,List.all_eq_true,List.mem_range] at ok
  have val := ok e he d hd (i%17) (by omega) (j%31) (by omega)
  simp only [ws,xs,Nat.mod_mod,beq_iff_eq] at val
  exact (beq_iff_eq.symm.trans ((congrArg (· = true) val).to_iff)).trans beq_iff_eq

def ones (m : Nat) : GridMemory.Inputs Nat m :=
  ⟨fun _ _ => 1,fun _ _ _ => 1⟩

def Observed (c : Code) :=
  ∃ g, graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ ext i j (rows : Nat → Nat),
    i < 256*m → j < 4096 → rows (i/256*256) < 4 → rows i < 4 →
      (∀ u, u < 4096 → GridMemory.operands c g ext (ones m) rows i j u =
         some (atCell output 4096 i j,1,1)) ∧
      ∃ a b, factors c g ext m i j rows ws xs 0 = some (a,b) ∧
        (scaledWord a b = scaledWord (ws (rows i) j) (xs i) ↔ rows (i/256*256) = rows i)

theorem observed (metaOk : Certified c) (stream : GridMemory.Supplied c)
    (ok : separated = true) : Observed c := by
  obtain ⟨_,_,g,hg,all⟩ := metaOk
  obtain ⟨g',hg',values⟩ := stream
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  refine ⟨g',hg',?_⟩
  intro m hm ext i j rows hi hj head lane
  obtain ⟨_,_,meta'⟩ := all m hm ext i j rows hi hj head
  simp only [Cell,writer] at meta'
  obtain ⟨_,_,_,_,_,_,_,_,factor⟩ := meta'
  have read := factor Nat ws xs 0
  rw [ite_eq_right (show rows i ≠ 0xffffffff by omega)] at read
  refine ⟨?_,_,_,read,distinct ok _ _ _ _ head lane⟩
  intro u hu
  obtain ⟨_,_,result⟩ := (values m hm ext rows ⟨i,hi⟩ ⟨j,hj⟩ ⟨_,head⟩ rfl).2 Nat (ones m) u hu
  exact result

#print axioms observed
end Hcu.Contiguous.GridScale
