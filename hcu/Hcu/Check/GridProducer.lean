import Hcu.Check.GridBuffer

namespace Hcu.Contiguous.GridProducer
open Attention Raw
open Entry (rd scalar put both aStart weight)

-- Live SGPRs at PC 481. M0 is overwritten there before every issue
-- group, including at the loop back edge.
structure State where
  base : Nat
  limit : Nat
  format : Nat
  remaining : Nat
  page : Nat
  reset : Nat
  capacity : Nat
  step : Nat
  issued : Nat
  total : Nat
  deriving DecidableEq, Repr

def state (f : Entry.File) (issued total : Nat) : Option State := do
  return ⟨← Entry.pair f 44,← rd f 46,← rd f 47,← Entry.pair f 56,← rd f 60,
    ← rd f 80,← rd f 72,← rd f 101,issued,total⟩

def file (d : State) : Entry.File :=
  let f := both {} 44 d.base
  let f := both (put (put f 46 d.limit) 47 d.format) 56 d.remaining
  let f := put (put (put f 60 d.page) 80 d.reset) 72 d.capacity
  put (put (put f 101 d.step) 81 d.issued) 5 d.total

def initial (c : Code) (f : Entry.File) : Option State := do
  -- s_lshr_b32 s5,s23,6 and s_mov_b32 s81,0.
  guard (c[474]? == some 0x8f058617 && c[480]? == some 0xbed10080)
  state f 0 ((← rd f 23)/64)

def cmp (f : Entry.File) (word : Nat) : Option Bool := do
  guard (word/65536 == 0xbf04)
  let a ← Entry.src f (word%256) 0
  let b ← Entry.src f (word/256%256) 0
  return decide ((BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt)

def round (c : Code) (d : State) : Option (State × Array Nat × Bool) := do
  let mut f := file d
  let mut pages := #[]
  for p in [:8] do
    f ← scalar f false 0 (← c[481+2*p]?)
    guard (c[482+2*p]? == some (two 0xe05d1000 (0x800b00e0+p)))
    pages := pages.push (← rd f 124)
  guard (c[497]? == some 0xbf8a0000)
  for i in [498:509] do
    f ← scalar f false 0 (← c[i]?)
  guard (!(← cmp f (← c[509]?)))
  guard (c[511]? == some 0xbf8c0f70 && c[512]? == some 0xbf8a0000)
  return (← state f (← rd f 81) (← rd f 5),pages,← cmp f (← c[513]?))

def reset (w : Nat) := 1024*w+2^17*w
def model (e x w g : Nat) : State :=
  let n := 8192*(4096-256*x)+16-128*g
  ⟨aStart e x-16+128*g,n,0x20000,n,reset w+32768*(g%2),reset w,65536,128,g,64⟩
def pages (w g : Nat) :=
  ((List.range 8).map fun p => reset w + 32768*(g%2) + 4096*p).toArray

def check (c : Code) :=
  c[474]? == some 0x8f058617 && c[480]? == some 0xbed10080 &&
  (List.range 4).all fun e => (List.range 16).all fun x =>
    (List.range 4).all fun w => (List.range 64).all fun g =>
      round c (model e x w g) == some (model e x w (g+1),pages w g,decide (g+1 < 64))

def replay (c : Code) (f : Entry.File) : Nat → Option State
  | 0 => initial c f
  | g+1 => do
    let (next,_,again) ← round c (← replay c f g)
    guard again
    return next

variable {c : Code} {e x w g m b : Nat} {f : Entry.File}

theorem first (ok : check c = true) (hw : w < 4)
    (valid : Entry.inspect f m b (8+w) e = true) :
    initial c f = some (model e (Dispatch.x m b) w 0) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [Entry.inspect,Bool.and_eq_true,List.all_cons,beq_iff_eq] at valid
  have ww : (8+w)%4 = w := by omega
  rw [ww] at valid
  have a : Entry.pair f 44 = some (aStart e (Dispatch.x m b)-16) := by grind
  have n : rd f 46 = some (2*4096*(4096-256*Dispatch.x m b)+16) := by grind
  have len : Entry.pair f 56 = some (2*4096*(4096-256*Dispatch.x m b)+16) := by grind
  have fmt : rd f 47 = some 0x20000 := by grind
  have page : rd f 60 = some (1024*w + 2^17*w) := by grind
  have orig : rd f 80 = some (1024*w + 2^17*w) := by grind
  have cap : rd f 72 = some 65536 := by grind
  have st : rd f 101 = some 128 := by grind
  have tot : rd f 23 = some 4096 := by grind
  simp [initial,ok.1.1,ok.1.2,state,model,a,n,len,fmt,page,orig,cap,st,tot,reset,guard]

theorem next (ok : check c = true) (he : e < 4) (hx : x < 16)
    (hw : w < 4) (hg : g < 64) :
    round c (model e x w g) = some (model e x w (g+1),pages w g,decide (g+1 < 64)) := by
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.2 e he x hx w hw g hg

theorem replayed (ok : check c = true) (he : e < 4) (hx : x < 16)
    (hw : w < 4) (init : initial c f = some (model e x w 0)) (hg : g < 64) :
    replay c f g = some (model e x w g) := by
  induction g with
  | zero => exact init
  | succ g ih =>
    simp only [replay,ih (by omega),Option.bind_eq_bind,Option.bind_some,
      next ok he hx hw (by omega : g < 64),decide_eq_true hg]
    rfl

theorem terminates (ok : check c = true) (he : e < 4) (hx : x < 16)
    (hw : w < 4) (init : initial c f = some (model e x w 0)) :
    replay c f 64 = none := by
  rw [replay, replayed ok he hx hw init (by decide : 63 < 64)]
  simp only [Option.bind_eq_bind,Option.bind_some,next ok he hx hw (by decide : 63 < 64)]
  rfl

#print axioms terminates

def request (d : State) (delta : Nat) : Option Nat := do
  guard (d.format == 0x20000 && delta+16 ≤ d.limit && d.base+delta+16 ≤ 2^48)
  return d.base+delta

def dest (m0 lane : Nat) := m0%2^17 + (16*lane + 32*(m0/2^17%4))%1024

theorem packet {p l : Nat} (he : e < 4) (hx : x < 16) (hw : w < 4) (hg : g < 64)
    (hp : p < 8) (hl : l < 64) :
    let d := model e x w g
    let a := d.base+Feed.aOffset 4096 w p l
    request d (Feed.aOffset 4096 w p l) = some a ∧
    weight+33554432*e ≤ a ∧ a+16 ≤ weight+33554432*(e+1) ∧
    ((pages w g)[p]?).map (fun m0 => dest m0 l) =
      some (32768*(g%2)+Feed.packet w p l) := by
  have base : 16 ≤ aStart e x := by unfold aStart weight; omega
  have test : (model e x w g).format == 0x20000 &&
      Feed.aOffset 4096 w p l + 16 ≤ (model e x w g).limit &&
      (model e x w g).base + Feed.aOffset 4096 w p l + 16 ≤ 2^48 := by
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    refine ⟨⟨rfl,?_⟩,?_⟩ <;> simp only [model] <;> unfold Feed.aOffset Feed.aRow <;> try omega
    unfold aStart weight
    omega
  refine ⟨by unfold request; rw [test]; rfl,?_,?_,?_⟩
  · simp only [model,Feed.aOffset,Feed.aRow,aStart]; omega
  · simp only [model,Feed.aOffset,Feed.aRow,aStart]; omega
  have a : (reset w + 32768*(g%2) + 4096*p)%2^17 =
      1024*w + 32768*(g%2) + 4096*p := by unfold reset; omega
  have b : (reset w + 32768*(g%2) + 4096*p)/2^17%4 = w := by
    have q : (reset w + 32768*(g%2) + 4096*p)/131072 = w := by unfold reset; omega
    rw [show (2:Nat)^17=131072 by decide,q,Nat.mod_eq_of_lt hw]
  simp [pages,hp,dest,a,b,Feed.packet]
  omega

#print axioms replayed
#print axioms packet

-- The observed pair consists of a global byte and the LDS byte reached
-- from the pre-increment M0. A disabled transaction has no source.
def issue (c : Code) (f : Entry.File) (p : GridLDS.Byte) : Option (Nat × Nat) := do
  let d ← replay c f p.gen
  let (_,slots,_) ← round c d
  let m0 ← slots[p.panel]?
  let v ← ALU.lane c (512+64*p.wave+p.lane)
  let delta ← (v[256+(224+p.panel)]!).map (fun z => z.eval (2*4096) 0 0)
  let a ← request d delta
  return (a+p.off,dest m0 p.lane+p.off)

def physical (c : Code) (graph : Sync.Graph) (ext : Bool) (m b : Nat)
    (rows : Nat → Nat) (p : GridLDS.Byte) := do
  let f ← (Entry.runWith c graph ext m b (8+p.wave) (Entry.memory m rows)).toOption
  issue c f p

theorem burst {p : GridLDS.Byte} (ok : check c = true) (alu : Feed.Aligned c)
    (he : e < 4) (hx : Dispatch.x m b < 16) (live : GridLDS.Valid 64 p)
    (entry : Entry.inspect f m b (8+p.wave) e = true) :
    (issue c f p).map Prod.fst = GridLDS.globalByte f p ∧
    (issue c f p).map Prod.snd = some (GridLDS.addr p) ∧
    ∃ a, issue c f p = some (a,GridLDS.addr p) ∧
      weight+33554432*e ≤ a ∧ a < weight+33554432*(e+1) := by
  obtain ⟨hg,hw,hp,hl,hb⟩ := live
  have d := replayed ok he hx hw (first ok hw entry) hg
  obtain ⟨v,lane,_,off⟩ := alu.2.1 _ _ _ hw hp hl
  obtain ⟨rq,low,high,eq⟩ := packet he hx hw hg hp hl
  obtain ⟨m0,slot,hit⟩ := Option.map_eq_some_iff.mp eq
  let a := (model e (Dispatch.x m b) p.wave p.gen).base +
    Feed.aOffset 4096 p.wave p.panel p.lane
  have got : issue c f p = some (a+p.off,GridLDS.addr p) := by
    simp only [issue,d,next ok he hx hw hg,Option.bind_eq_bind,Option.bind_some,slot,
      lane,off 4096,rq,Option.pure_def,hit,GridLDS.addr,a]
  refine ⟨?_,by rw [got]; rfl,_,got,by unfold a; omega,by unfold a; omega⟩
  simp only [Entry.inspect,Bool.and_eq_true,List.all_cons,beq_iff_eq] at entry
  have base : Entry.pair f 44 = some (aStart e (Dispatch.x m b)-16) := by grind
  have ld : rd f 36 = some 4096 := by grind
  simp [got,a,GridLDS.globalByte,base,ld,model]

def Mapped (c : Code) :=
  ∃ graph, Entry.graph c = some graph ∧ ∀ m, m ∈ Entry.heights → ∀ ext i j (rows : Nat → Nat),
    i < 256*m → j < 4096 → rows (i/256*256) < 4 →
    let (b,t,r) := Dispatch.writer m i j
    ∀ u byte, u < 4096 → byte < 2 →
      let q := GridLDS.Use.mk t r u byte
      ∀ clock : GridLDS.Schedule 64, GridLDS.Last clock q (GridLDS.src q) ∧
        ∀ p, GridLDS.Last clock q p →
          physical c graph ext m b rows p =
            some (Entry.sourceA (rows (i/256*256)) j (Feed.logical u)+byte,GridLDS.offset q)

theorem mapped (ok : check c = true) (alu : Feed.Aligned c) (entry : Entry.Reading c) :
    Mapped c := by
  obtain ⟨graph,hg,read⟩ := GridLDS.delivery entry
  obtain ⟨graph',hg',each⟩ := entry
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨graph,hg,?_⟩
  intro m hm ext i j rows hi hj he
  dsimp only [Dispatch.writer]
  intro u byte hu hb clock
  let q := GridLDS.Use.mk (Interior.owner (i%256) (j%256)) (Interior.source (i%256) (j%256)) u byte
  obtain ⟨ht,hr,_⟩ := Interior.onto (i%256) (j%256) (by omega) (by omega)
  have valid : GridLDS.InRange 64 q := ⟨ht,hr,hu,hb⟩
  refine ⟨GridLDS.latest clock valid,?_⟩
  intro p prior
  have global := (read m hm ext i j rows hi hj he u byte hu hb clock).2 p prior
  obtain ⟨hp,addr,_,_⟩ := prior
  obtain ⟨f,run,pre,_⟩ := (each m hm ext i j rows hi hj he).1 (8+p.wave)
    (by have := hp.2.1; omega)
  have hx := (Dispatch.onto (i:=i/256) (m:=m) (j:=j/256) (by omega) (by omega)).2.1
  obtain ⟨same,_,a,hit,_⟩ := burst ok alu he (by rw [hx]; omega) hp pre.2
  dsimp only [Dispatch.writer,GridLDS.globalRead] at global
  rw [run] at global
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some] at global
  rw [← same,hit,Option.map_some,Option.some.injEq] at global
  rw [← global]
  simp only [physical,run,Except.toOption,Option.bind_eq_bind,Option.bind_some,hit,addr]

#print axioms mapped

-- The address used to read a BF16 must agree with two independent
-- byte routes. Never retry with a formula if the interpreter fails.
def address (c : Code) (graph : Sync.Graph) (ext : Bool) (m b : Nat)
    (rows : Nat → Nat) (t r u : Nat) := do
  let lo := GridLDS.Use.mk t r u 0
  let hi := GridLDS.Use.mk t r u 1
  let (a,l) ← physical c graph ext m b rows (GridLDS.src lo)
  let (z,h) ← physical c graph ext m b rows (GridLDS.src hi)
  guard (l == GridLDS.offset lo && h == GridLDS.offset hi && z == a+1)
  return a

def operands {α} (c : Code) (graph : Sync.Graph) (ext : Bool) (d : GridMemory.Inputs α m)
    (rows : Nat → Nat) (i j u : Nat) : Option (Nat × α × α) := do
  let (b,t,r) := Dispatch.writer m i j
  let (dst,a,z) ← GridMemory.access c graph ext m rows i j u
  let w ← address c graph ext m b rows t r u
  let v ← GridBuffer.Actual c graph ext m b rows t r u
  guard (w == a && v == z)
  return (dst,← GridMemory.read d v,← GridMemory.read d w)

def Supplied (c : Code) :=
  ∃ g, Entry.graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ (ext : Bool) (rows : Nat → Nat)
    (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4), rows (i.val/256*256) = e.val →
    Entry.FromTable c g ext m i j rows ∧
    ∀ (α : Type) (d : GridMemory.Inputs α m) u, u < 4096 →
      ∃ k : Fin 4096, k.val = Feed.logical u ∧
        operands c g ext d rows i j u = some (Dispatch.atCell Entry.output 4096 i j,
          d.tokens i k,d.weights e j k)

theorem supplied (entry : Entry.Reading c) (right : GridBuffer.Core c) (left : Mapped c) :
    Supplied c := by
  obtain ⟨graph,hg,all⟩ := entry
  obtain ⟨g',hg',asrc⟩ := left
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  obtain ⟨g',hg',bsrc⟩ := right
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨graph,hg,?_⟩
  intro m hm ext rows i j e label
  have he : rows (i.val/256*256) < 4 := by rw [label]; exact e.isLt
  obtain ⟨tbl,cell⟩ := all m hm ext i j rows i.isLt j.isLt he
  obtain ⟨addrB,_⟩ := bsrc m hm ext i j rows i.isLt j.isLt he
  refine ⟨tbl,?_⟩
  intro α d u hu
  let k : Fin 4096 := ⟨Feed.logical u,by unfold Feed.logical Masked.logicalK; omega⟩
  refine ⟨k,rfl,?_⟩
  have route := GridMemory.route tbl cell u hu
  -- read from a canonical schedule. Mapped proves agreement for every
  -- admissible schedule, including different packet completion orders.
  have byte := fun b h => asrc m hm ext i j rows i.isLt j.isLt he u b hu h (GridLDS.serial 64)
  obtain ⟨lo,l⟩ := byte 0 (by decide)
  obtain ⟨hi,h⟩ := byte 1 (by decide)
  have first := l _ lo
  have second := h _ hi
  rw [label] at route first second
  simp only [operands,address,Dispatch.writer,route,addrB u hu,first,second,
    Option.bind_eq_bind,Option.bind_some,Nat.add_zero,beq_self_eq_true,
    Bool.and_self,guard,ite_true,Option.pure_def,← show k.val = Feed.logical u from rfl,
    GridMemory.readA,GridMemory.readB]

#print axioms supplied

-- Re-run the mutated instructions, without Feed.headers or the image
-- identity check. Offending addresses are observations of the model.
def seed := put (file (model 0 0 0 0)) 23 4096
def sample (c : Code) (g p : Nat) := issue c seed ⟨g,0,p,0,0⟩
def edit (c : Code) (pc literal : Nat) :=
  c.setIfInBounds pc (two (fst c pc) literal)
def nop (c : Code) (pc : Nat) := c.setIfInBounds pc 0xbf800000

def hazard (c : Code) :=
  sample c 0 0 == some (weight,0) &&
  sample (edit c 483 0) 0 0 == some (weight,0) &&
  sample (edit c 483 0) 0 1 == some (weight+262144,0) &&
  sample c 1 0 == some (weight+128,32768) &&
  sample (edit c 505 0) 1 0 == some (weight+128,0) &&
  sample (nop c 500) 1 0 == some (128,32768) &&
  sample c 2 0 == some (weight+256,0) &&
  sample (nop c 508) 2 0 == some (weight+256,65536) &&
  sample (edit c 506 0xffff) 2 0 == some (weight+256,65536)

def Altered (c : Code) :=
  sample c 0 0 = some (weight,0) ∧
  sample (edit c 483 0) 0 0 = some (weight,0) ∧
  sample (edit c 483 0) 0 1 = some (weight+262144,0) ∧
  sample c 1 0 = some (weight+128,32768) ∧
  sample (edit c 505 0) 1 0 = some (weight+128,0) ∧
  sample (nop c 500) 1 0 = some (128,32768) ∧
  sample c 2 0 = some (weight+256,0) ∧
  sample (nop c 508) 2 0 = some (weight+256,65536) ∧
  sample (edit c 506 0xffff) 2 0 = some (weight+256,65536)

theorem altered (h : hazard c = true) : Altered c := by
  simpa only [hazard,Bool.and_eq_true,beq_iff_eq,and_assoc,Altered] using h

def controls (c : Code) :=
  let d := model 3 15 3 63
  let expected := some (model 3 15 3 64,pages 3 63,false)
  -- The borrow is dead in this case. Losing the low subtraction,
  -- the bound update or the final counter increment is observable.
  round (nop c 502) d == expected &&
    (round (nop c 501) d).any (fun z => z.1.limit == d.limit && z.1.remaining == d.remaining) &&
    (round (nop c 504) d).any (fun z => z.1.limit == d.limit && z.1.remaining+128 == d.remaining) &&
    (round (nop c 498) d).any (fun z => z.1.issued == 63 && z.2.2)

#print axioms altered
end Hcu.Contiguous.GridProducer
