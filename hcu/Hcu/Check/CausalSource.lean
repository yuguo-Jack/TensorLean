import Hcu.Check.CausalK
import Std.Data.HashSet.Lemmas

namespace Hcu.Attention.CausalSource
open Raw

abbrev Pred := Array (List Nat)

def add (p : Pred) (j i : Nat) := p.modify j (i :: ·)
def parents (g : Sync.Graph) : Pred := Id.run do
  let mut p := Array.replicate g.size []
  for i in [:g.size] do
    match g[i]! with
    | .halt => pure ()
    | .barrier j => p := add p j i
    | .edge j h =>
      p := add p j i
      if j != h then p := add p h i
  return p

def pred (p : Pred) (i : Nat) := p[i]?.getD []
def covers (p : Pred) (g : Sync.Graph) :=
  (List.range g.size).all fun i =>
    Exec.Targets (fun j => (pred p j).contains i) g[i]!

def Covers (p : Pred) (g : Sync.Graph) :=
  ∀ i j n, g[i]? = some n → Exec.Edges n j → i ∈ pred p j

theorem covered {p g} (ok : covers p g = true) : Covers p g := by
  simp only [covers,List.all_eq_true,List.mem_range] at ok
  intro i j n node edge
  obtain ⟨hi,e⟩ := getElem?_eq_some_iff.mp node
  have h := ok i hi
  rw [getElem!_pos g i hi,e] at h
  cases n with
  | halt => contradiction
  | barrier a => change j = a at edge; subst j; exact List.contains_iff_mem.mp h
  | edge a b =>
    simp only [Exec.Targets,Bool.and_eq_true,List.contains_iff_mem] at h
    change j = a ∨ j = b at edge
    rcases edge with rfl|rfl
    · exact h.1
    · exact h.2

-- A demand has an exclusive use point and a contiguous VGPR tuple.
-- width=0 checks a control point only. Unknown clobbers reject the proof.
structure Demand where
  usePC : Nat
  reg : Nat
  width : Nat
  source : Nat → Bool
  full : Nat → Bool := fun _ => true

-- Same s_or_saveexec_b64 form as Reconverge.merge. This update
-- changes EXEC and an SGPR pair but leaves every VGPR unchanged.
def preserved (c : Code) (i r : Nat) :=
  let w := fst c i
  let d := w%256
  -- Only the reviewed LDS forms bypass VGPRs. FP16 MMAC writes
  -- four consecutive registers, just as the BF16 variant does.
  if w/65536 == 0xe055 || w/65536 == 0xe05d then
    256 ≤ r && (w == 0xe0551000 || w == 0xe05d1000) && c[i]?.any (radix ≤ ·)
  else if w/256 == 0xffd000 then
    d+4 ≤ 256 && 256 ≤ r && (r < 256+d || 256+d+4 ≤ r) && c[i]?.any (radix ≤ ·)
  else (256 ≤ r && d < 104 && d%2 == 0 && w == 0xbe802100+65537*d) ||
    CausalTail.protectedReg c i r

def keeps (c : Code) (d : Demand) (i : Nat) :=
  (List.range d.width).all fun a => preserved c i (256+d.reg+a)

-- Backward worklist. The proof below checks closure independently of
-- the proposal, including multiple entry edges and loop-carried values.
def demand (p : Pred) (d : Demand) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := [d.usePC]
  for _ in [:(2*p.size+1)] do
    let j::rest := todo | break
    todo := rest
    if seen.contains j then continue
    seen := seen.insert j
    for i in pred p j do
      if !d.source i then todo := i::todo
  return seen

def Needs (g : Sync.Graph) (i : Nat) (c : Code) :=
  ∀ s, Reconverge.Reaches c g i s → s.active = -1

def provenance (l : Reconverge.Labels) (d : Demand) (i : Nat) :=
  d.source i && (!d.full i || decide (Reconverge.label l i = .full))

def localOK (l : Reconverge.Labels) (p : Pred) (c : Code) (d : Demand) (seen : Std.HashSet Nat) :=
  seen.contains d.usePC && !seen.contains 0 &&
  seen.toList.all fun j => (pred p j).all fun i =>
    provenance l d i || (seen.contains i && keeps c d i)

def check (l : Reconverge.Labels) (p : Pred) (c : Code) (d : Demand) := localOK l p c d (demand p d)

def Reaches (g : Sync.Graph) (c : Code) (d : Demand) :=
  ∀ xs, WidePack.Arrive g d.usePC xs → ∃ i newer older,
    d.source i = true ∧ (d.full i = true → Needs g i c) ∧ xs = newer ++ i :: older ∧
    ∀ j ∈ newer, ∀ a, a < d.width → preserved c j (256+d.reg+a) = true

theorem reaching {g p c d l} (exec : ∀ i, Reconverge.label l i = .full → Needs g i c) (edges : Covers p g) (ok : check l p c d = true) :
    Reaches g c d := by
  let seen := demand p d
  change localOK l p c d seen = true at ok
  simp only [localOK,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    Std.HashSet.mem_toList,Std.HashSet.contains_iff_mem] at ok
  suffices aux : ∀ pc xs, WidePack.Arrive g pc xs → pc ∈ seen → ∃ i newer older,
      d.source i = true ∧ (d.full i = true → Needs g i c) ∧ xs = newer ++ i :: older ∧
      ∀ j ∈ newer, ∀ a, a < d.width → preserved c j (256+d.reg+a) = true
    from fun xs h => aux _ xs h ok.1.1
  intro pc xs path
  induction path with
  | start =>
    intro mem
    have absent := ok.1.2
    rw [Std.HashSet.contains_iff_mem.mpr mem] at absent
    contradiction
  | @next i j n xs path node edge ih =>
    intro hj
    have prev := ok.2 j hj i (edges i j n node edge)
    simp only [Bool.or_eq_true,Bool.and_eq_true,Std.HashSet.contains_iff_mem,
      keeps,List.all_eq_true,List.mem_range] at prev
    rcases prev with defn|⟨mem,unmodified⟩
    · simp only [provenance,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
        decide_eq_true_eq] at defn
      refine ⟨i,[],xs,defn.1,?_,rfl,by simp⟩
      intro req
      exact exec i (defn.2.resolve_left (by simp [req]))
    obtain ⟨u,v,w,hu,he,hv,stable⟩ := ih mem
    refine ⟨u,i::v,w,hu,he,by rw [hv]; rfl,?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|h
    · exact unmodified
    · exact stable l h

def fixed (pc reg width src : Nat) : Demand := ⟨pc,reg,width,(· == src),fun _ => width != 0⟩

def seed (c : Code) (v i : Nat) : Bool := Id.run do
  let w := fst c i
  if w/2^25 == 63 && [1,56].contains (w/512%256) then
    let d := w/2^17%256
    return v == d || (w/512%256 == 56 && v == d+1)
  let d := w%256
  if w/256 == 0xd39540 then return d ≤ v && v < d+2
  return matrix w && d ≤ v && v < d+4

structure Gate where
  pc : Nat
  base : Nat
  address : Nat
  saved : Nat
  left : Nat
  right : Nat
  deriving BEq, DecidableEq, Repr

-- A proposal, not an assumption. Full loads must prove full EXEC,
-- cleared loads need an earlier zero for every word, and the split
-- form must independently certify its entire masked scratch window.
inductive Loading
  | full | cleared | split | guarded (p : Gate)
  deriving DecidableEq, BEq, Repr

def fallback (mode : Loading) (c : Code) (r i : Nat) :=
  let w := fst c i
  w == 0x7e000280+131072*r || (mode == .split && 299 ≤ i && i ≤ 314 && w == 0x7e000208+131072*r)

def allowedLoad (mode : Loading) (i : Nat) :=
  match mode with
  | .guarded p => p.pc+39 ≤ i && i ≤ p.pc+40
  | .split => 356 ≤ i && i < 360
  | _ => true

def aWord (mode : Loading) (c : Code) (trans : Bool) (s : Step) (a : Nat) : Demand :=
  let load := if a == 0 then s.lo else s.hi
  ⟨s.pc,s.a+a,1,(fun i =>
    (i == load && (if trans then (fst c i == 0xd2130000+s.a+a || fst c i == 0xd2960000+s.a+a)
      else allowedLoad mode i && fst c i / 65536 == 0xdc5c && snd c i / 2^24 ≤ s.a+a &&
        s.a+a < snd c i / 2^24 + 4)) || (!trans && mode != .full && fallback mode c (s.a+a) i)),
    fun i => trans || mode == .full || i != load⟩

def initWord (c : Code) (s : Step) (a atPC : Nat) : Demand :=
  ⟨atPC,s.a+a,1,fallback .cleared c (s.a+a),fun _ => true⟩

def inputs (mode : Loading) (c : Code) (trans : Bool) (last : Option Step) (s : Step) : List Demand :=
  [fixed s.pc s.b 2 s.readPC,fixed s.pc 0 0 s.waitPC,fixed s.waitPC 0 0 s.readPC,
    aWord mode c trans s 0,aWord mode c trans s 1] ++
  (if trans then [] else match mode with
    | .cleared => [initWord c s 0 s.lo,initWord c s 1 s.lo]
    | .guarded p => [initWord c s 0 p.pc,initWord c s 1 p.pc]
    | _ => []) ++
  match last with
  | none => (List.range 4).map fun i => ⟨s.pc,s.c+i,1,seed c (s.c+i),fun _ => true⟩
  | some prev => [fixed s.pc s.c 4 prev.pc]

def requests (mode : Loading) (c : Code) (trans : Bool) (last : Option Step) : List Step → List Demand
  | [] => []
  | s::ss => inputs mode c trans last s ++ requests mode c trans (some s) ss

def all (mode : Loading) (c : Code) (qs : List Chain) :=
  qs.flatMap fun q => requests mode c q.transposed none q.steps

-- The forward load reuses v5..v11 for address arithmetic before it
-- loads v5..v20. These temporary writes are enabled only on lanes
-- about to be overwritten. A whole-register liveness test is unsound
-- for inferring the *value* on the disabled lanes.
def predicated (c : Code) (i : Nat) :=
  let w := fst c i
  [16,18,19,25,28].contains (w/2^25) ||
    (w/2^25 == 63 && w/512%256 == 1) || [0xd1e8,0xd28f].contains (w/65536)

def scratchOK (c : Code) (i : Nat) :=
  [4,5,126,127].all (CausalTail.protectedReg c i) &&
  (predicated c i || (List.range 16).all fun a => preserved c i (261+a))

def initRegs := [19,17,15,13,11,9,7,5,20,18,16,14,12,10,8,6]
def window (c : Code) (g : Sync.Graph) :=
  c[292]? == some 0x7d868425 && c[293]? == some 0xbe84206a &&
  c[294]? == some 0x8884047e && c[296]? == some 0xbe880080 &&
  c[298]? == some 0xbe842104 && c[315]? == some 0x88fe047e &&
  c[316]? == some 0xbf880035 && c[360]? == some 0x87fe047e &&
  [295,297].all (fun i => [4,5,8,126,127].all (CausalTail.protectedReg c i)) &&
  (List.range 16).all (fun a => c[299+a]? == some (0x7e000208+131072*initRegs[a]!)) &&
  (List.range' 317 39).all (scratchOK c) &&
  (List.range 4).all (fun a =>
    c[356+a]? == some (two (0xdc5c8000+64*a) (0x7f0016+2^24*(5+4*a)))) &&
  (List.range' 292 68).all (fun i =>
    decide (g[i]? = some (.edge (i+1) (if i == 316 then 360 else i+1)))) &&
  WidePack.linearIn g 291 359

-- One bit of EXEC. saved is the mask at PC 294. At PC 298 the
-- previous EXEC replaces it. EXEC at PC 315 then selects valid rows.
def masks (entry invalid : Bool) :=
  let narrowed := entry && invalid
  let saved := xor narrowed entry
  let fill := narrowed || saved
  let load := xor fill narrowed
  (fill,load,load || narrowed)

theorem partition (invalid : Bool) : masks true invalid = (true,!invalid,true) := by
  cases invalid <;> decide

abbrev Bank := Nat → BitVec 32
abbrev Update := Nat → Bank → Bank

def run (c : Code) (invalid : Bool) (old packet : Bank) (u : Update) : Bank :=
  let m := masks true invalid
  let zeroed := fun r => if m.1 && initRegs.contains r then 0 else old r
  let temp := (List.range' 317 39).foldl
    (fun f i => if m.2.1 && predicated c i then u i f else f) zeroed
  fun r => if m.2.1 && 5 ≤ r && r < 21 then packet r else temp r

theorem value {r : Nat} (hr : 5 ≤ r) (lt : r < 21) (c : Code)
    (invalid : Bool) (old packet : Bank) (u : Update) :
    run c invalid old packet u r = if invalid then 0 else packet r := by
  have covered : ∀ j : Fin 21, 5 ≤ j.val → initRegs.contains j.val = true := by decide
  have member : r ∈ initRegs := List.contains_iff_mem.mp (covered ⟨r,lt⟩ hr)
  have identity (l : List Nat) (f : Bank) :
      l.foldl (fun a i => if false && predicated c i then u i a else a) f = f := by
    induction l <;> simp_all
  cases invalid
  · simp [run,partition,hr,lt]
  · unfold run
    rw [partition]
    simp only [Bool.not_true,identity]
    simp [member]

def Forward (c : Code) (g : Sync.Graph) :=
  window c g = true ∧
  (∀ pc xs, 356 ≤ pc → pc < 360 → WidePack.Arrive g pc xs →
    ∀ j, 291 ≤ j → j < pc → j ∈ xs) ∧
  ∀ z t r old packet u, z < 3 → t < 256 → 5 ≤ r → r < 21 →
    run c (!(CausalTail.enabled z t)) old packet u r =
      if CausalTail.logical z t < 129 then packet r else 0

theorem forward {c g} (ok : window c g = true) : Forward c g := by
  refine ⟨ok,?_,?_⟩
  · intro pc xs _ h path
    have lin := ((Bool.and_eq_true _ _).mp ok).2
    exact WidePack.visit lin path (by omega)
  intro z t r old packet u hz ht hr lt
  rw [value hr lt]
  simp [Bool.eq_false_iff,CausalTail.live hz ht]
  split <;> split <;> first | rfl | omega

-- Short masked packet. Six operands are part of the certificate.
-- The compare reads a signed SGPR and a lane value, the saved SGPR
-- pair must be preserved until EXEC is restored after both loads.
def guarded (c : Code) (g : Sync.Graph) (p : Gate) :=
  let j := p.pc
  let d := p.saved
  let r := p.base
  let a := p.address
  d < 104 && d%2 == 0 && p.left < 104 && p.right < 256 &&
  r+8 ≤ 256 && a+2 ≤ 256 && (a+2 ≤ r || r+8 ≤ a) &&
  c[j]? == some (two 0xd0c40000 (p.left+512*(256+p.right))) &&
  c[j+1]? == some (0xbe802000+65536*d) && c[j+2]? == some 0xbf88002e &&
  (List.range' (j+3) 36).all (fun i =>
    [d,d+1,126,127].all (CausalTail.protectedReg c i) &&
    (predicated c i || (List.range 8).all fun t => preserved c i (256+r+t))) &&
  (List.range 2).all (fun t =>
    c[j+39+t]? == some (two (0xdc5c8000+64*t) (0x7f0000+a+2^24*(r+4*t)))) &&
  c[j+41]? == some (0x87fe007e+256*d) &&
  (List.range' j 41).all (fun i =>
    decide (g[i]? = some (.edge (i+1) (if i == j+2 then j+41 else i+1)))) &&
  WidePack.linearIn g j (j+40)

def smallRun (c : Code) (p : Gate) (active : Bool) (old packet : Bank) (u : Update) : Bank :=
  let temp := (List.range' (p.pc+3) 36).foldl
    (fun f i => if active && predicated c i then u i f else f) old
  fun r => if active && p.base ≤ r && r < p.base+8 then packet r else temp r

def Short (c : Code) (g : Sync.Graph) (p : Gate) :=
  guarded c g p = true ∧
  (∀ i xs, p.pc+39 ≤ i → i ≤ p.pc+40 → WidePack.Arrive g i xs →
    ∀ j, p.pc ≤ j → j < i → j ∈ xs) ∧
  ∀ r active old packet u, p.base ≤ r → r < p.base+8 → old r = 0 →
    smallRun c p active old packet u r = if active then packet r else 0

theorem short {c g p} (ok : guarded c g p = true) : Short c g p := by
  refine ⟨ok,?_,?_⟩
  · intro i xs _ lt path
    exact WidePack.visit ((Bool.and_eq_true _ _).mp ok).2 path lt
  intro r active old packet u lo hi zero
  have identity (l : List Nat) (f : Bank) :
      l.foldl (fun a i => if false && predicated c i then u i a else a) f = f := by
    induction l <;> simp_all
  cases active
  · unfold smallRun
    simp only [identity]
    simp [zero]
  · simp [smallRun,lo,hi]

def sites (c : Code) (qs : List Chain) :=
  (List.range c.size).all fun i =>
    !(matrix (fst c i)) || qs.any (fun q => q.steps.any fun s => s.pc == i)

def head (mode : Loading) (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) :=
  match mode with
  | .split => window c g && decide (Reconverge.label l 292 = Reconverge.Fact.full)
  | .guarded p => guarded c g p && decide (Reconverge.label l p.pc = Reconverge.Fact.full)
  | _ => true

def accepts (mode : Loading) (c : Code) (qs : List Chain) (l : Reconverge.Labels) :=
  sites c qs && (Sync.graph c).any fun g =>
    head mode c g l && covers (parents g) g && (all mode c qs).all (check l (parents g) c)

-- Reverse histories store the nearest producer first. Extract the
-- prefix belonging to any particular occurrence of a repeated PC.
theorem earlier {g i xs} (path : WidePack.Arrive g i xs) {pc a b}
    (h : xs = a ++ pc :: b) : WidePack.Arrive g pc b := by
  induction path generalizing a with
  | start => simp at h
  | next p _ _ ih =>
    cases a with
    | nil => simp at h; obtain ⟨rfl,rfl⟩ := h; exact p
    | cons _ a =>
      simp only [List.cons_append,List.cons.injEq] at h
      exact ih h.2

theorem requestsFor {mode c trans prev ss s} (h : s ∈ ss) :
    ∃ prior, ∀ d ∈ inputs mode c trans prior s, d ∈ requests mode c trans prev ss := by
  induction ss generalizing prev with
  | nil => contradiction
  | cons u ss ih =>
    rcases List.mem_cons.mp h with rfl|rest
    · exact ⟨prev,fun d mem => List.mem_append_left _ mem⟩
    · obtain ⟨prior,all⟩ := ih (prev:=some u) rest
      exact ⟨prior,fun d mem => List.mem_append_right _ (all d mem)⟩

def Supplied (mode : Loading) (bf : Bool) (c : Code) (g : Sync.Graph) (qs : List Chain) (pc : Nat) (history : List Nat) :=
  ∃ q ∈ qs, ∃ s ∈ q.steps, s.pc = pc ∧ Contracts q ∧
    checkStep c bf q.transposed s = true ∧
    ∃ prev, ∀ d ∈ inputs mode c q.transposed prev s, Reaches g c d ∧
      (d.usePC = pc → ∃ i newer older,
      d.source i = true ∧ (d.full i = true → Needs g i c) ∧
      history = newer ++ i :: older ∧
      ∀ j ∈ newer, ∀ a, a < d.width → preserved c j (256+d.reg+a) = true)

def Certified (mode : Loading) (bf : Bool) (c : Code) (qs : List Chain) :=
  ∃ g, Sync.graph c = some g ∧
    (mode = .split → Forward c g ∧ Needs g 292 c) ∧
    (∀ p, mode = .guarded p → Short c g p ∧ Needs g p.pc c) ∧
    (∀ d ∈ all mode c qs, Reaches g c d) ∧
    ∀ pc b, WidePack.Arrive g pc b → matrix (fst c pc) = true → Supplied mode bf c g qs pc b

theorem certify {c mode bf qs fs l} (ok : accepts mode c qs l = true) (r : Raw.Checked c bf qs fs)
    (m : Reconverge.accepts c l = true) : Certified mode bf c qs := by
  obtain ⟨_,_,_,raw,_⟩ := r
  cases graph : Sync.graph c with
  | none => simp [accepts,graph] at ok
  | some g =>
    simp only [Reconverge.accepts,graph] at m
    have ex : ∀ i, Reconverge.label l i = .full → Needs g i c := by
      intro i hi s reach
      have inv := Reconverge.invariant m reach
      rw [hi] at inv
      exact inv
    simp only [accepts,sites,graph,Option.any_some,Bool.and_eq_true,List.all_eq_true,
      List.mem_range] at ok
    have every : ∀ d ∈ all mode c qs, Reaches g c d :=
      fun d hd => reaching ex (covered ok.2.1.2) (ok.2.2 d hd)
    refine ⟨g,graph,?_,?_,every,?_⟩
    · intro len
      have h := ok.2.1.1
      simp only [len,head,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨forward h.1,ex 292 h.2⟩
    · intro p eq
      have h := ok.2.1.1
      simp only [eq,head,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨short h.1,ex p.pc h.2⟩
    intro pc b hist mm
    have lt : pc < c.size := by
      by_cases h : pc < c.size
      · exact h
      cases hh : c[pc]? with
      | none => simp [fst,hh,matrix,radix] at mm
      | some _ => exact (getElem?_eq_some_iff.mp hh).1
    have owned := ok.1 pc lt
    simp only [mm,Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at owned
    obtain ⟨q,hq,s,hs,e⟩ := owned
    obtain ⟨contract,_,_,chk⟩ := raw q hq
    obtain ⟨prev,mem⟩ := requestsFor (mode:=mode) (c:=c) (trans:=q.transposed) (prev:=none) hs
    refine ⟨q,hq,s,hs,e,contract,chk _ hs,prev,?_⟩
    intro d hd
    have sub : d ∈ all mode c qs := List.mem_flatMap.mpr ⟨q,hq,mem d hd⟩
    exact ⟨every d sub,fun usePC => every d sub b (by rw [usePC]; exact hist)⟩

-- Mutate the graph, register writes and EXEC requirements independently
-- of the input digest. Removing a predecessor must also be detected.
def edits (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) (s : Step) :=
  let p := parents g
  let load := fixed s.pc s.b 2 s.readPC
  let clobber := 0x7e000280+131072*s.b
  let other := 0x7e000280+131072*((s.b+2)%256)
  let bypass := p.modify s.pc (0 :: ·)
  !covers (p.set! s.pc []) g &&
  !check l bypass c load &&
  !check l p (c.set! (s.pc-1) clobber) load &&
  check l p (c.set! (s.pc-1) other) load &&
  !check (l.set! s.readPC .free) p c load

def rejects (mode : Loading) (c : Code) (qs : List Chain) (l : Reconverge.Labels) :=
  (Sync.graph c).any fun g =>
    qs.all (fun q => q.steps.head?.any (edits c g l)) &&
    (match mode with
     | .guarded p => [0,1,2,39,40,41].all (fun a => !guarded (c.set! (p.pc+a) 0xbf800000) g p) &&
        !guarded (c.set! (p.pc+5) (0xbe800180+65536*p.saved)) g p &&
        !guarded (c.set! (p.pc+5) 0xbefe0180) g p
     | .split => [292,293,294,296,298,299,314,315,316,356,357,358,359,360].all
      (fun pc => !window (c.set! pc 0xbf800000) g) &&
      window (c.set! 340 0xbe800104) g &&
      !window (c.set! 340 0xbe840180) g &&
      !window (c.set! 344 0xbefe0180) g
     | _ => true)

end Hcu.Attention.CausalSource
