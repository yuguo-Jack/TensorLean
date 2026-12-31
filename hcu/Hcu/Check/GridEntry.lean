import Hcu.Check.Dispatch
import Hcu.Check.Synchrony

namespace Hcu.Contiguous.Entry

-- Count full 256-row tiles. The same finite set drives every executable
-- check, the statement of the resulting theorems and the layout adapter.
def heights := List.range' 1 11

theorem bounds {m : Nat} (h : m ∈ heights) : 1 ≤ m ∧ m ≤ 11 := by
  simp only [heights,List.mem_range'_1] at h
  omega
open Attention Raw

-- One problem, batch=split=1. Internal table has a 4-byte prefix.
-- Use disjoint illustrative virtual ranges, with the first origin
-- straddling a 32-bit borrow at PC 137 and a carry at PC 377.
def args := 0x10000
def table := 0x20000
def layout := 0x30000
def weight := 0x100000000
def token := 0x200000000
def output := 0x300000000
def scaleA := 0x400000000
def scaleB := 0x500000000

def words (p : Nat) := #[p%radix,p/radix]
def head (ext : Bool) :=
  #[1] ++ words (if ext then table else 0) ++ words (if ext then 0 else table) ++
  -- External MODE 1000 sets wgm=1. PC 1 reads split at offset 24.
  #[if ext then 1 else 0,1] ++ words layout

def desc (ext : Bool) (m : Nat) : Array Nat :=
  (if ext then #[] else #[0]) ++ #[4096,256*m,1,4096] ++
  words output ++ words output ++ words weight ++ words token ++
  #[4096,4096*256*m,4096,4096*256*m,4096,4096*4096,4096,4096*256*m,0x3f800000] ++
  (if ext then #[0,0,0,0,0,0,0] else #[0]) ++ words scaleA ++ words scaleB

structure File where
  s : Array Nat := Array.replicate 128 radix
  pending : List (Nat × Nat) := []
  scc : Bool := false
  vccz : Bool := false
  groupAddr : Nat := 0
  sync : Nat := 0
  deriving Inhabited, Repr

def rd (f : File) (r : Nat) : Option Nat := do
  let v ← f.s[r]?
  guard (v < radix)
  return v

def pair (f : File) (r : Nat) : Option Nat := do
  return (← rd f r) + radix*(← rd f (r+1))

def put (f : File) (r v : Nat) := { f with s := f.s.set! r (v%radix) }
def both (f : File) (r v : Nat) := put (put f r v) (r+1) (v/radix)

def src (f : File) (r lit : Nat) : Option Nat := do
  if r < 128 then return ← rd f r
  if r ≤ 192 then return r-128
  if r ≤ 208 then return radix-(r-192)
  if r == 244 then return 0x40000000
  if r == 255 then return lit
  none

-- Resolve SMEM addresses on issue. A pending destination is unreadable
-- until the projected LGKM zero wait, including an overwritten base.
def load (f : File) (ext : Bool) (m w lit : Nat) : Option File := do
  let base ← pair f (2*(w%64))
  let off ← if w/2^17%2 == 1 then some lit else rd f lit
  let address := base+off
  let (start,region) := if address < table then (args,head ext) else (table,desc ext m)
  guard (start ≤ address && address%4 == 0)
  let mut g := f
  for k in [:2^(w/2^18%8)] do
    let r := w/64%128+k
    let v ← region[(address-start)/4+k]?
    guard (r < 128 && !g.pending.any (fun p => p.1 == r))
    g := {g with s := g.s.set! r radix, pending := (r,v)::g.pending}
  return g

def scalar (f : File) (ext : Bool) (m word : Nat) : Option File := do
  let w := word%radix
  let hi := w/65536
  let lit := word/radix-1
  let d := hi%128
  let op := hi-d
  let a := w%256
  let b := w/256%256
  if [0xc002,0xc006,0xc008,0xc00a,0xc012].contains hi then
    guard (word ≥ radix)
    return ← load f ext m w lit
  if word == 0xbf800000 then return f
  if word == 0xbf8cc07f then
    return f.pending.foldl (fun g p => put g p.1 p.2) {f with pending := []}
  if op == 0xb400 then return {f with scc := (← rd f d) == w%65536}
  if hi == 0xbf12 && b == 128 then return {f with scc := (← pair f a) == 0}
  if op == 0xbe80 && b == 1 then return both f d (← pair f a)
  if [0x8e80,0x8f80].contains op then
    let n ← pair f a
    let shift := (← src f b lit)%64
    let v := if op == 0x8e80 then (n <<< shift)%(radix*radix) else n >>> shift
    return both {f with scc := v != 0} d v
  guard ((word ≥ radix) == (a == 255 || (op != 0xbe80 && b == 255)))
  let x ← src f a lit
  if op == 0xbe80 then
    guard (b == 0 || b == 2)
    return if b == 0 || f.scc then put f d x else f
  let y ← src f b lit
  if hi == 0xbf06 then return {f with scc := x == y}
  if hi == 0xbf09 then return {f with scc := x ≥ y}
  if hi == 0xbf0a then return {f with scc := x < y}
  if op == 0x8500 then return put f d (if f.scc then x else y)
  if op == 0x9200 then return put f d (x*y)
  if op == 0x9600 then return put f d (x*y/radix)
  if [0x8000,0x8200,0x9780].contains op then
    let z := (if op == 0x9780 then 4*x else x) + y +
      (if op == 0x8200 && f.scc then 1 else 0)
    return put {f with scc := z ≥ radix} d z
  if [0x8080,0x8180,0x8280].contains op then
    let z := y + if op == 0x8280 && f.scc then 1 else 0
    let v := (x+radix-z)%radix
    let flag := if op == 0x8180 then (x/2^31 != y/2^31 && x/2^31 != v/2^31) else x < z
    return put {f with scc := flag} d v
  let v ← match op with
    | 0x8600 => some (x &&& y)
    | 0x8700 => some (x ||| y)
    | 0x8e00 => some ((x <<< (y%32))%radix)
    | 0x8f00 => some (x >>> (y%32))
    | _ => none
  return put {f with scc := v != 0} d v

-- Contract for the pinned reciprocal / convert / u24 multiply sequence.
-- q is supplied by the device. Prove both the masked increment and the
-- masked zero, including the boundary where q undershoots by one.
def split24 (a d q : Nat) :=
  let r := (radix + a - ((q%2^24)*(d%2^24))%radix)%radix
  if r = d then ((q+1)%radix,0) else (q,r)

theorem recover {a d q : Nat} (size : a < 2^24) (h : 0 < d) (small : d < 2^24)
    (lo : q*d ≤ a) (hi : a ≤ q*d+d) :
    split24 a d q = (a/d,a%d) := by
  have width : radix = 4294967296 := rfl
  have lq := Nat.mul_le_mul_left q h
  rw [Nat.mul_one] at lq
  rw [← Dispatch.correct a d q h lo hi]
  simp only [split24,Nat.mod_eq_of_lt (show q < 2^24 by omega),
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (show q*d < radix by omega),
    show radix+a-q*d = (a-q*d)+radix by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (show a-q*d < radix by omega),
    Nat.mod_eq_of_lt (show q+1 < radix by omega),Dispatch.adjust]


-- Only lane zero is selected after the captured full-EXEC restore.
-- There is intentionally no agreement condition on lanes 1..63.
abbrev Estimates := Fin 64 → Nat

def readFirst (active : BitVec 64) (values : Estimates) :=
  (List.finRange 64).find? (fun (l : Fin 64) => active.getLsbD l.val) |>.map values

theorem first (v : Estimates) : readFirst (-1) v = some (v 0) := by rfl

def corrected (a d : Nat) (qs : Estimates) :=
  (readFirst (-1) (fun l => (split24 a d (qs l)).1),
   readFirst (-1) (fun l => (split24 a d (qs l)).2))

theorem firstOnly (a d : Nat) (qs : Estimates) (size : a < 2^24)
    (h : 0 < d) (small : d < 2^24)
    (lo : qs 0*d ≤ a) (hi : a ≤ qs 0*d+d) :
    corrected a d qs = (some (a/d),some (a%d)) := by
  unfold corrected
  rw [first,first,recover size h small lo hi]

-- PCs 75..98 use (r != 0) rather than (r = d) for a ceiling.
-- Both sizes are exact multiples of 256 for every supported launch.
def ceil256 (a q : Nat) :=
  let r := (radix + a - ((q%2^24)*256)%radix)%radix
  if r != 0 then (q+1)%radix else q

theorem firstCeil (n : Nat) (qs : Estimates) (size : 256*n < 2^24)
    (lo : qs 0*256 ≤ 256*n) (hi : 256*n ≤ qs 0*256+256) :
    readFirst (-1) (fun l => ceil256 (256*n) (qs l)) = some n := by
  rw [first]
  have w : radix = 4294967296 := rfl
  have small : qs 0 < 2^24 := by omega
  have product : qs 0 * 256 < radix := by omega
  have rem : (radix + 256*n - qs 0*256)%radix = 256*(n-qs 0) := by
    rw [show radix + 256*n - qs 0*256 = 256*(n-qs 0)+radix by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [ceil256,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt product,rem]
  rw [Nat.mod_eq_of_lt (show qs 0 + 1 < radix by omega)]
  by_cases eq : n = qs 0
  · simp [eq]
  · rw [ite_eq_left (by simp only [bne_iff_ne]; omega)]
    congr 1; omega

def FirstLane :=
  (∀ a d qs, a < 2^24 → 0 < d → d < 2^24 →
    (qs : Estimates) 0*d ≤ a → a ≤ qs 0*d+d →
    corrected a d qs = (some (a/d),some (a%d))) ∧
  ∀ n (qs : Estimates), 256*n < 2^24 → qs 0*256 ≤ 256*n → 256*n ≤ qs 0*256+256 →
    readFirst (-1) (fun l => ceil256 (256*n) (qs l)) = some n

theorem sufficient : FirstLane := ⟨firstOnly,firstCeil⟩

def divAt (f : File) (r d : Nat) : Option (Nat × Nat) := do
  let a ← rd f r
  guard (0 < d && d < 2^24 && a < 2^24)
  return (a/d,a%d)

-- Uniform-input vector blocks are contracted only under the exact opcode
-- guards below. Nonuniform address ALU is checked in Feed.Aligned.
def macros (c : Code) :=
  Dispatch.guards c && Feed.headers c &&
  c.extract 141 144 == #[two 0xd042006a 0x10028,0xbf860001,0xbe970080] &&
  c.extract 312 328 == #[
    0x8e448126,two 0xd285000a 0x20c44,0x33f41509,0x69f5f490,
    0x8e448126,two 0xd285000a 0x20c44,0x33f61512,0x69f7f690,
    0x8e448126,two 0xd285000a 0x20e44,0x33f81509,0x69f9f890,
    0x8e448126,two 0xd285000a 0x20e44,0x33fa1512,0x69fbfa90]

-- Stop on the first visit to the requested PC. The label fetch is a
-- separate transition. Neither segment can silently cross that fetch.
def segment (c : Code) (g : Sync.Graph) (ext : Bool) (m wave start stop : Nat)
    (initial : File) : Except Nat File := do
  let mut f := initial
  let mut pc := start
  for _ in [:474] do
    if pc == stop then return f
    if pc == 226 || pc ≥ 474 then throw pc
    let some word := c[pc]? | throw pc
    let hi := word/65536%65536
    if Raw.branch (word%radix) then
      let some (Sync.Node.edge left right) := g[pc]? | throw pc
      let take ← match hi with
        | 0xbf82 => pure true
        | 0xbf84 => pure (!f.scc)
        | 0xbf85 => pure f.scc
        | 0xbf86 => pure f.vccz
        | _ => throw pc
      pc := if take then right else left
    else
      match pc with
      | 7 => pc := 8 -- v246 = tid
      | 75 =>
        let some (x,rx) := divAt f 20 256 | throw pc
        let some (y,ry) := divAt f 21 256 | throw pc
        if rx != 0 || ry != 0 then throw pc
        f := put (put f 9 x) 10 y
        pc := 99
      | 104 | 120 =>
        let some d := rd f (if pc == 104 then 56 else 9) | throw pc
        let some (q,_) := divAt f 2 d | throw pc
        f := put f 56 q
        pc := if pc == 104 then 115 else 131
      | 141 =>
        let some a := rd f 40 | throw pc
        if a != 0x3f800000 then throw pc
        f := {f with vccz := true}
        pc := 142
      | 144 =>
        f := put f 73 wave
        pc := 146
      | 147 => pc := 186
      | 203 =>
        let some d := rd f 58 | throw pc
        let some (q,r) := divAt f 57 d | throw pc
        f := put (put f 2 q) 3 r
        pc := 216
      | 231 => pc := 291
      | 312 => pc := 348
      | 463 =>
        f := put f 60 (1024*(wave%4))
        pc := 470
      | _ =>
        let some next := scalar f ext m word | throw pc
        f := next
        pc := pc+1
  throw pc

-- PC 226 writes a uniform inline constant to a VGPR. Decode the
-- following OFFEN load independently of the fixed-word image check.
-- A completed request carries its byte address, VGPR destination and
-- the SGPR selected by readfirstlane. The only supported wait drains
-- VM entirely and the barrier must occur before the transfer.
structure Request where
  addr : Nat
  vgpr : Nat
  sgpr : Nat
  deriving Repr, DecidableEq

def issue (f : File) (mov buf wait barrier transfer : Nat) : Option Request := do
  let v := mov/2^17%256
  let a := mov%512
  guard (mov == 0x7e000200 + v*2^17 + a && 128 ≤ a && a ≤ 192)
  let lo := buf%radix
  let hi := buf/radix-1
  let dst := hi/256%256
  let s := hi/65536%32*4
  guard (buf ≥ radix && lo/4096 == 0xe0501 && hi/2^21 == 1024 && hi%256 == v)
  let base ← pair f s
  let limit ← rd f (s+2)
  let offset := (a-128)+lo%4096
  let p := base+offset
  guard (offset+4 ≤ limit && rd f (s+3) == some 0x20000 && p%4 == 0)
  let out := transfer/2^17%256
  guard (wait == 0xbf8c0f70 && barrier == 0xbf8a0000 && out < 102 &&
    transfer == 0x7e000500 + out*2^17 + dst)
  return ⟨p,dst,out⟩

def request (c : Code) (f : File) (m : Nat) : Option Request := do
  let q ← issue f (← c[226]?) (← c[227]?) (← c[228]?) (← c[229]?) (← c[230]?)
  guard (layout ≤ q.addr && q.addr+4 ≤ layout+4*(256*m))
  return q

abbrev Memory := Nat → Option Nat

-- An unmapped or unaligned dword cannot supply a default label.
def memory (m : Nat) (rows : Nat → Nat) (p : Nat) : Option Nat :=
  if layout ≤ p ∧ p+4 ≤ layout+4*(256*m) ∧ p%4 = 0 then
    some (rows ((p-layout)/4))
  else none

theorem readRow {m i : Nat} (rows : Nat → Nat) (bound : i < 256*m) :
    memory m rows (layout+4*i) = some (rows i) := by
  unfold memory
  split
  · rw [show (layout+4*i-layout)/4 = i by omega]
  · unfold layout at *; omega

def resume (c : Code) (g : Sync.Graph) (ext : Bool) (m wave : Nat)
    (f : File) (q : Request) (response : Option Nat) : Except Nat File :=
  match response with
  | none => .error 227
  | some d =>
    if d ≥ radix then .error 227 else
    let v := readFirst (-1) (fun _ => d)
    match v with
    | none => .error 230
    | some x =>
      match segment c g ext m wave 231 474 (put {f with sync := f.sync+1} q.sgpr x) with
      | .ok z => .ok {z with groupAddr := q.addr}
      | .error pc => .error pc

def runWith (c : Code) (g : Sync.Graph) (ext : Bool) (m b wave : Nat)
    (mem : Memory) : Except Nat File :=
  match segment c g ext m wave 0 226 (put (both {} 0 args) 2 b) with
  | .error pc => .error pc
  | .ok f =>
    match request c f m with
    | none => .error 226
    | some q => resume c g ext m wave f q (mem q.addr)

-- Enumerate the four possible responses once. Lift to an arbitrary row
-- table by substitution at the address actually requested by the wave.
def run (c : Code) (g : Sync.Graph) (ext : Bool) (m b wave expert : Nat) :=
  runWith c g ext m b wave (fun _ => some expert)

theorem substituted {c g ext m b w e f} (h : run c g ext m b w e = .ok f)
    {mem : Memory} (same : mem f.groupAddr = some e) :
    runWith c g ext m b w mem = .ok f := by
  unfold run runWith at h
  unfold runWith
  split at h
  · contradiction
  next pre _ =>
    split at h
    · contradiction
    next q _ =>
      have addr : f.groupAddr = q.addr := by
        simp only [resume,first] at h
        split at h
        · contradiction
        split at h
        · cases h; rfl
        · contradiction
      rw [addr] at same
      rw [same]
      exact h

def aStart (e x : Nat) := weight+2*4096*(4096*e+256*x)
def bStart (y : Nat) := token+2*4096*(256*y)
def inspect (f : File) (m b wave e : Nat) : Bool :=
  let x := Dispatch.x m b
  let y := Dispatch.y m b
  let aLen := 2*4096*(4096-256*x)+16
  let bLen := 2*4096*(256*m-256*y)+16
  let m0 := 1024*(wave%4)+2^17*(wave%4)
  f.pending.isEmpty && f.sync == 1 && f.groupAddr == layout+1024*y &&
  ([(2,x),(3,y),(4,0),(9,16),(10,m),(20,4096),(21,256*m),(22,1),(23,4096),
    (32,4096),(33,1048576*m),(34,4096),(35,1048576*m),(36,4096),(37,4096*4096),(38,4096),(40,0x3f800000),(41,0),
    (42,1),(46,aLen),(47,0x20000),(50,2*(256*m-256*y)),(51,0x20000),
    (60,m0),(72,65536),(73,wave),(74,4096),(76,12),(78,2),(79,0),(80,m0),
    (96,e),(100,128),(101,128)] : List (Nat × Nat)).all (fun p => rd f p.1 == some p.2) &&
  ([(24,output),(26,output),(44,aStart e x-16),
    (48,bStart y-16+0x50000000*radix),(56,aLen),(82,bLen-8192),
    (84,aStart e x-16+8192),(88,aLen-8192),(92,scaleA),(94,scaleB),(98,layout)] :
    List (Nat × Nat)).all (fun p => pair f p.1 == some p.2)

def valid (c : Code) (g : Sync.Graph) (ext : Bool) (m b w e : Nat) : Bool :=
  match run c g ext m b w e with
  | .ok f => inspect f m b w e
  | .error _ => false

def graph (c : Code) := Sync.graph (c.extract 0 474)

def check (c : Code) : Bool := macros c &&
  match graph c with
  | none => false
  | some g => Entry.heights.all fun m => [false,true].all fun ext =>
    (List.range (16*m)).all fun b => (List.range 12).all fun w =>
      (List.range 4).all (valid c g ext m b w)

def Prepared (c : Code) (g : Sync.Graph) (ext : Bool) (m b w e : Nat) (f : File) :=
  run c g ext m b w e = .ok f ∧ inspect f m b w e = true

def Launch (c : Code) (g : Sync.Graph) :=
  ∀ m, m ∈ Entry.heights → ∀ (ext : Bool) b w e, b < 16*m → w < 12 → e < 4 →
    ∃ f, Prepared c g ext m b w e f

theorem launched {c : Code} (h : check c = true) :
    macros c = true ∧ ∃ g, graph c = some g ∧ Launch c g := by
  simp only [check,Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  cases hg : graph c with
  | none => simp [hg] at h
  | some g =>
    refine ⟨g,rfl,?_⟩
    have yes := h.2
    rw [hg] at yes
    simp only [List.all_eq_true,List.mem_range] at yes
    intro m hm ext b w e hb hw he
    have ok := yes m hm ext (by cases ext <;> simp) b hb w hw e he
    unfold valid at ok
    cases hr : run c g ext m b w e with
    | error pc => simp [hr] at ok
    | ok f => exact ⟨f,hr,by simpa [hr] using ok⟩

-- Consumer and producer run independently. Read the consumer's B
-- descriptor, the producer's A descriptor and both original pitches.
def fetch (producer consumer : File) (t r u : Nat) : Option (Nat × Nat) := do
  let a ← pair producer 44
  let b ← pair consumer 48
  let lda ← rd producer 36
  let ldb ← rd consumer 38
  let stride ← rd consumer 74
  return Feed.addresses (a+16) (b%2^48+16) lda ldb stride t r u

def store (f : File) (t r : Nat) : Option Nat := do
  return Interior.location (← pair f 24) (← rd f 4) (← rd f 2) (← rd f 3) (← rd f 32) t r

def post (f : File) (m b e : Nat) : Bool :=
  let x := Dispatch.x m b
  let y := Dispatch.y m b
  pair f 44 == some (aStart e x-16) &&
  pair f 48 == some (bStart y-16+0x50000000*radix) &&
  rd f 36 == some 4096 && rd f 38 == some 4096 && rd f 74 == some 4096 &&
  pair f 24 == some output && rd f 4 == some 0 &&
  rd f 2 == some x && rd f 3 == some y && rd f 32 == some 4096 &&
  f.groupAddr == layout+1024*y && rd f 96 == some e

theorem readBack {m b w e f} (h : inspect f m b w e = true) :
    post f m b e = true := by
  simp only [inspect,Bool.and_eq_true,List.all_cons] at h
  simp only [post,Bool.and_eq_true]
  grind

open Dispatch
def sourceA (e j k : Nat) := weight+2*((4096*e+j)*4096+k)
def sourceB (i k : Nat) := token+2*(i*4096+k)
def supply (t u : Nat) := 8 + (Feed.la t u)%4

def Cell (c : Code) (g : Sync.Graph) (ext : Bool) (m e i j : Nat) :=
  let (b,t,r) := writer m i j
  ∃ consumer, Prepared c g ext m b (t/64) e consumer ∧
    consumer.groupAddr = layout+4*(i/256*256) ∧ rd consumer 96 = some e ∧
    store consumer t r = some (atCell output 4096 i j) ∧
    (∀ d, Feed.result d 64 t r = Feed.spec d 64 (i%256) (j%256)) ∧
    ∀ u, u < 4096 → ∃ producer, Prepared c g ext m b (supply t u) e producer ∧
      Feed.Routed c 64 t r u ∧
      fetch producer consumer t r u =
        some (sourceA e j (Feed.logical u),sourceB i (Feed.logical u)) ∧
      sourceA e j (Feed.logical u)+2 ≤ weight+2*4096*4096*4 ∧
      sourceB i (Feed.logical u)+2 ≤ token+2*4096*256*m

theorem loaded {m b e a z} (ha : post a m b e = true) (hz : post z m b e = true)
    (hy : y m b < 11) (t r u : Nat) :
    fetch a z t r u = some (sourceA e (256*x m b + Interior.col t r) (Feed.logical u),
      sourceB (256*y m b + Interior.idx t r) (Feed.logical u)) := by
  simp only [post,Bool.and_eq_true,beq_iff_eq] at ha hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pa,_⟩,la⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,pb⟩,_⟩,lb⟩,s⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hz
  have hi : 16 ≤ aStart e (x m b) := by unfold aStart weight; omega
  have lo : 16 ≤ bStart (y m b) := by unfold bStart token; omega
  have mask : (bStart (y m b)-16+0x50000000*radix)%2^48+16 = bStart (y m b) := by
    unfold bStart token radix; omega
  simp [fetch,pa,pb,la,lb,s,Nat.sub_add_cancel hi,mask,
    Feed.inputs _ _ _ _ _ _ _ _ hi lo]
  unfold sourceA sourceB aStart bStart
  omega

theorem cell {c g m e i j} (h : Launch c g) (grid : Grid c 64)
    (hm : m ∈ Entry.heights) (ext : Bool) (he : e < 4) (hi : i < 256*m) (hj : j < 4096) :
    Cell c g ext m e i j := by
  have small := (Entry.bounds hm).2
  let b := block m (i/256) (j/256)
  let t := Interior.owner (i%256) (j%256)
  let r := Interior.source (i%256) (j%256)
  obtain ⟨hb,hx,hy⟩ := onto (m:=m) (i:=i/256) (j:=j/256) (by omega) (by omega)
  change b < 16*m at hb
  change x m b = j/256 at hx
  change y m b = i/256 at hy
  obtain ⟨ht,hr,ix,jx⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  change t < 512 at ht
  change Interior.idx t r = i%256 at ix
  change Interior.col t r = j%256 at jx
  have cover := (grid.2.2 m (by omega)).2 output 4096 (by decide)
  have tile := cover.1 i j hi hj
  dsimp only [writer] at tile
  obtain ⟨z,hz⟩ := h m hm ext b (t/64) e hb (by omega) he
  have zPost := readBack hz.2
  refine ⟨z,hz,?_,?_,?_,tile.2.2.1,?_⟩
  · simp only [post,Bool.and_eq_true,beq_iff_eq] at zPost
    rw [zPost.1.2,hy]; omega
  · simp only [post,Bool.and_eq_true,beq_iff_eq] at zPost
    exact zPost.2
  · simp only [post,Bool.and_eq_true,beq_iff_eq] at zPost
    obtain ⟨⟨⟨⟨⟨⟨⟨_,p⟩,batch⟩,xx⟩,yy⟩,ld⟩,_⟩,_⟩ := zPost
    simp [store,p,batch,xx,yy,ld]
    exact tile.1.2.2.2
  intro u hu
  obtain ⟨a,ha⟩ := h m hm ext b (supply t u) e hb (by unfold supply; omega) he
  have hk : Feed.logical u < 4096 := by unfold Feed.logical Masked.logicalK; omega
  refine ⟨a,ha,tile.2.1 u hu,?_,?_,?_⟩
  · have eq := loaded (readBack ha.2) zPost (by omega) t r u
    rw [hx,hy,ix,jx,Nat.div_add_mod,Nat.div_add_mod] at eq
    exact eq
  · unfold sourceA; omega
  · unfold sourceB; omega

-- Run through the early producer exit or the last consumer store.
-- The entry barrier precedes both core rendezvous phases.
def finish (c : Code) (f : File) : Option Trace := do
  let w ← rd f 73
  let k ← rd f 23
  guard (k%64 == 0 && rd f 40 == some 0x3f800000 && rd f 41 == some 0 &&
    f.sync == 1 && f.pending.isEmpty)
  let tr ← (play c w (k/64)).toOption
  return {tr with barriers := #[229] ++ tr.barriers}

def Complete (c : Code) (g : Sync.Graph) :=
  ∀ m, m ∈ Entry.heights → ∀ (ext : Bool) b w e, b < 16*m → w < 12 → e < 4 →
    ∃ f, Prepared c g ext m b w e f ∧ finish c f =
      some {expected w 64 with barriers := #[229] ++ (expected w 64).barriers}

theorem complete {c g} (h : Launch c g) (grid : Grid c 64) : Complete c g := by
  intro m hm ext b w e hb hw he
  obtain ⟨f,hf⟩ := h m hm ext b w e hb hw he
  have core := grid.2.1.1.2.2.2.1 w hw
  have pre : rd f 73 = some w ∧ rd f 23 = some 4096 ∧ rd f 40 = some 0x3f800000 ∧
      rd f 41 = some 0 ∧ f.sync = 1 ∧ f.pending.isEmpty = true := by
    have ok := hf.2
    simp only [inspect,Bool.and_eq_true,List.all_cons,beq_iff_eq] at ok
    grind
  obtain ⟨wave,k,alpha,beta,barrier,empty⟩ := pre
  exact ⟨f,hf,by simp [finish,wave,k,alpha,beta,barrier,empty,core,guard]⟩

def Whole (c : Code) :=
  Grid c 64 ∧ macros c = true ∧ ∃ g, graph c = some g ∧ Complete c g ∧
    ∀ m, m ∈ Entry.heights → ∀ ext e i j, e < 4 → i < 256*m → j < 4096 →
      Cell c g ext m e i j

theorem certify {c} (ok : check c = true) (grid : Grid c 64) : Whole c := by
  obtain ⟨flags,g,graph,h⟩ := launched ok
  exact ⟨grid,flags,g,graph,complete h grid,fun _ hm ext _ _ _ => cell h grid hm ext⟩

-- Every producer and consumer in this workgroup uses the same
-- immutable m_indices backing. The final file is exactly the one
-- used by Prepared, so fetch/store and finish refer to this run.
def FromTable (c : Code) (g : Sync.Graph) (ext : Bool)
    (m i j : Nat) (rows : Nat → Nat) :=
  let b := block m (i/256) (j/256)
  let p := layout+4*(i/256*256)
  let e := rows (i/256*256)
  ∀ w, w < 12 → ∃ f,
    runWith c g ext m b w (memory m rows) = .ok f ∧
    Prepared c g ext m b w e f ∧ f.groupAddr = p ∧
    memory m rows p = rd f 96 ∧ rd f 96 = some e ∧
    finish c f = some {expected w 64 with barriers := #[229] ++ (expected w 64).barriers}

theorem fromTable {c g m i j} (ok : Complete c g) (hm : m ∈ Entry.heights) (ext : Bool)
    (rows : Nat → Nat) (hi : i < 256*m) (hj : j < 4096) (he : rows (i/256*256) < 4) :
    FromTable c g ext m i j rows := by
  intro w hw
  obtain ⟨hb,_,hy⟩ := onto (m:=m) (i:=i/256) (j:=j/256) (by omega) (by omega)
  obtain ⟨f,ready,done⟩ := ok m hm ext _ w _ hb hw he
  have postcond := readBack ready.2
  simp only [post,Bool.and_eq_true,beq_iff_eq] at postcond
  have addr : f.groupAddr = layout+4*(i/256*256) := by rw [postcond.1.2,hy]; omega
  have hit := readRow (i:=i/256*256) (m:=m) rows (by omega)
  exact ⟨f,substituted ready.1 (by rw [addr]; exact hit),ready,addr,
    hit.trans postcond.2.symm,postcond.2,done⟩

-- The two existential witnesses for an operand and for the row load
-- cannot choose different register files for the same dynamic wave.
theorem unique {c g ext m b w e f z}
    (one : Prepared c g ext m b w e f) (two : Prepared c g ext m b w e z) :
    f = z := Except.ok.inj (one.1.symm.trans two.1)

#print axioms fromTable
#print axioms unique

def Reading (c : Code) :=
  ∃ g, graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ ext i j rows,
    i < 256*m → j < 4096 → (rows : Nat → Nat) (i/256*256) < 4 →
    FromTable c g ext m i j rows ∧ Cell c g ext m (rows (i/256*256)) i j

theorem reading {c} (ok : Whole c) : Reading c := by
  obtain ⟨_,_,g,hg,steps,cells⟩ := ok
  refine ⟨g,hg,?_⟩
  intro m hm ext i j rows hi hj he
  exact ⟨fromTable steps hm ext rows hi hj he,cells m hm ext _ i j he hi hj⟩

#print axioms reading

-- Bypass the image guard in these mutations. A four-byte displacement
-- must still execute and pick expert 1 from the supplied table. An
-- unaligned/OOB access or a broken register or wait link must fail.
def probe (c : Code) : Option (Nat × Nat × Nat) := do
  let g ← graph c
  let f ← (runWith c g true 1 0 7 (memory 1 (fun i => i%4))).toOption
  return (f.groupAddr, ← rd f 96, ← pair f 44)

def labelEdits (c : Code) : Bool :=
  let moved := some (layout+4,1,aStart 1 0-16)
  probe c == some (layout,0,aStart 0 0-16) &&
  probe (c.set! 226 0x7e140284) == moved &&
  probe (c.set! 227 (two 0xe0501004 0x800bfa0a)) == moved &&
  probe (c.set! 227 (two 0xe0501001 0x800bfa0a)) == none &&
  probe (c.set! 227 (two 0xe0501400 0x800bfa0a)) == none &&
  probe (c.set! 227 (two 0xe0501000 0x800bfa0b)) == none &&
  probe (c.set! 227 (two 0xe0501000 0x800bfb0a)) == none &&
  probe (c.set! 228 0xbf800000) == none &&
  probe (c.set! 229 0xbf800000) == none &&
  probe (c.set! 230 0x7ec005fb) == none

-- Replace one scalar instruction at a time, preserving instruction
-- length. This deliberately bypasses the fixed-word guards: rejection
-- must arise in execution or from the live-out tests. The branch
-- addresses are recomputed from the edited words.
def lost (c : Code) (pc : Nat) : Bool :=
  let z := c.set! pc 0xbf800000
  c[pc]?.any (· < radix) && (graph z).any fun g =>
    [false,true].all fun ext => !valid z g ext 11 145 9 2

#print axioms sufficient
#print axioms recover
#print axioms certify
end Hcu.Contiguous.Entry
