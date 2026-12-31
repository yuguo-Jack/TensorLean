import Hcu.Check.CausalPath

namespace Hcu.Attention.CausalChoice
open Raw CausalPath
open CausalGrid (get scalar)

-- These are non-contiguous slices. Inputs at the indicated cuts
-- (including lengths, launch indices and restored spills) and
-- preservation of projected values are explicit hardware premises.
def step (f : CausalGrid.File) (word : Nat) : Option CausalGrid.File := do
  let w := word % radix
  let op := w / 2^23
  let dst := w / 65536 % 128
  if ![0x103,0x106,0x108,0x16e].contains op then return ← scalar f word
  guard (word < radix && dst < 104)
  if op == 0x16e then
    let a ← get f dst 0
    guard (w%65536 < 32768)
    return f.set! dst ((a+w%65536)%radix)
  guard (w%256 != 255 && w/256%256 != 255)
  let a ← get f (w%256) 0
  let b ← get f (w/256%256) 0
  let le := CausalTail.signed a ≤ CausalTail.signed b
  let z := if op == 0x103 then (a+radix-b)%radix
    else if op == 0x106 then (if le then a else b) else (if le then b else a)
  return f.set! dst z

abbrev Seeds := List (Nat × Nat)
def slice (c : Code) (input : Seeds) (ops : List Nat) : Option CausalGrid.File := do
  let mut f := Array.replicate 104 radix
  for (r,v) in input do
    guard (r < 104 && v < radix)
    f := f.set! r v
  for i in ops do f ← step f (← c[i]?)
  return f

def cmp (c : Code) (pc : Nat) (f : CausalGrid.File) : Option Bool := do
  let w ← c[pc]?
  let x ← get f (w%256) 0
  let y ← get f (w/256%256) 0
  match w/65536 with
  | 0xbf02 => return decide (CausalTail.signed x > CausalTail.signed y)
  | 0xbf05 => return decide (CausalTail.signed x ≤ CausalTail.signed y)
  | 0xbf06 => return x == y
  | _ => none

def q0 := [143,146,147,148,149,150,151,152,153,155,157,158,159,161,162]
def q1 := [1971,1972,1973,1974,1975,1976,1977,2081,2084,2085,2086,2087,2088,2089,
           2090,2091,2092,2093,2094,2095,2096,2097]
def kv1 := [2036,2038,2040,2041,2042,2043,2044,2144]

-- Inputs at distinct cuts can reuse the same SGPR, e.g. the
-- window is restored to s0 after computing the upper KV limit.
def condition (c : Code) (k : Kind) (x i : Nat) : Option Bool := do
  match k,i with
  | .out,193 => cmp c 191 (← slice c [(56,2-x),(33,129)] [190])
  | .out,212 => cmp c 211 (← slice c [(56,2-x),(33,129),(69,129),(7,0)]
      [190,194,195,196,197,198,199,200,201,202,203,204,206,208,209])
  | .dq,145 => cmp c 144 (← slice c [(6,x),(81,129)] [143])
  | .dq,511 => cmp c 468 (← slice c [(6,x),(81,129),(54,0),(3,129)] q0)
  | .dq,1979 => cmp c 1978 (← slice c [(57,129),(6,x)] (q1.take 7))
  | .dq,2083 => cmp c 2082 (← slice c [(57,129),(6,x),(95,129)] (q1.take 8))
  | .dq,2418 => cmp c 2412 (← slice c [(57,129),(6,x),(95,129),(54,0),(53,129)] q1)
  | .kv,173 => cmp c 166 (← slice c [(66,129),(6,x)] [165])
  | .kv,545 =>
    let f ← slice c [(6,x),(65,129)] [165,174,177,178,179,180]
    cmp c 541 (← slice c [(9,← get f 9 0),(56,← get f 56 0),(65,129),(66,129),(0,0)]
      [515,516,520,522,527,532,534,539])
  | .kv,2035 => cmp c 2033 (← slice c [(67,x)] [])
  | .kv,2146 => cmp c 2145 (← slice c [(67,x),(78,129),(59,129)] kv1)
  | .kv,2491 =>
    let f ← slice c [(67,x),(78,129),(72,129)] (kv1 ++ [2147,2149,2150,2151,2152])
    cmp c 2484 (← slice c [(47,← get f 47 0),(46,← get f 46 0),(72,129),(59,129),(0,0)]
      [2455,2465,2470,2472,2476,2478,2480,2482])
  | _,_ => none

-- The two KV tests need nonzero EXEC. Full EXEC on arrival is
-- independently discharged by Reconverge. The other masks are zero.
def vccZero (c : Code) (k : Kind) (i : Nat) (exec : BitVec 64) : Option Bool := do
  let (p,r) ← match k,i with
    | .out,1714 => some (1712,8)
    | .dq,1877 => some (1863,12)
    | .dq,3725 => some (3723,6)
    | .kv,744 => some (540,0)
    | .kv,2652 => some (2483,0)
    | _,_ => none
  let w ← c[p]?
  guard (w/256 == 0xbe8001+256*r && (← c[i-1]?) == 0x86ea007e+256*r)
  let mask : BitVec 64 ← match w%256 with
    | 128 => some 0
    | 193 => some (-1)
    | _ => none
  return (exec &&& mask) == 0

-- Bit 0 and bit 8 of the layout word at 0x228 select the LSE
-- indexing scheme. Replay the predicate slice for the contiguous
-- (zero) layout, preserving the difference between SCC and VCC.
def statSites : List Nat := [1574,1577,1583,1589,1592,1598]
def statTrace : List Nat :=
  List.range' 1558 26 ++ List.range' 1587 13

def statOperands : List (Nat × Nat) :=
  [(3,two 0xc0021082 0x228),(24,two 0x92c3ff42 0x80008),
   (1558,0xbf0d8042),(1559,0x858280c1),(1560,0x8888c102),
   (1561,0xbf0d8043),(1562,0x858480c1),(1563,0x888ac104),
   (1564,0x86840a02),(1565,0x8882c104),(1569,0x86847e04),
   (1570,0x8505800e),(1571,0x8504800d),(1572,0x86ea0a7e),(1573,0xbe8a01c1),
   (1575,0x86ea087e),(1576,0xbe8801c1),(1579,0xbe880180),
   (1582,0x86887e08),(1587,0xbe8a0180),(1588,0x86887e0a),
   (1590,0x86ea027e),(1591,0xbe8201c1),(1596,0xbe820180),(1597,0x86827e02)]

def statRoute (layout : Nat) (exec : BitVec 64) (i : Nat) : Option Bool :=
  let s2 : BitVec 64 := if layout.testBit 0 then -1 else 0
  let s8 := s2 ^^^ (-1)
  let s4 : BitVec 64 := if ((layout >>> 8) % 256).testBit 0 then -1 else 0
  let s10 := s4 ^^^ (-1)
  let inv := (s2 &&& s10) ^^^ (-1)
  match i with
  | 1574 => some ((exec &&& s10) == 0)
  | 1577 => some ((exec &&& s8) == 0)
  | 1583 => some (((0 : BitVec 64) &&& exec) == 0)
  | 1589 => some (((0 : BitVec 64) &&& exec) != 0)
  | 1592 => some ((exec &&& inv) == 0)
  | 1598 => some (((0 : BitVec 64) &&& exec) != 0)
  | _ => none

def statTaken (c : Code) (i : Nat) : Option Bool := do
  guard (statOperands.all fun p => c[p.1]? == some p.2)
  statRoute 0 (-1) i

def taken (c : Code) (k : Kind) (x i : Nat) : Option Bool := do
  if k == .out && statSites.contains i then return ← statTaken c i
  let w ← c[i]?
  match w/65536 with
  | 0xbf84 => return !(← condition c k x i)
  | 0xbf85 => condition c k x i
  | 0xbf86 => vccZero c k i (-1)
  | _ => none

def window (c : Code) : Kind → Bool
  | .out => c[17]? == some (two 0xc00201c2 0x1d8)
  | .dq => c[27]? == some (two 0xc0020d82 0x1d8)
  | .kv => c[31]? == some (two 0xc0020002 0x1d8) &&
    c[33]? == some (CausalGrad.saveSlot 213 7 0) &&
    c[506]? == some (CausalGrad.loadSlot 213 7 0) &&
    c[2454]? == some (CausalGrad.loadSlot 213 7 0)

def evalAll (c : Code) (k : Kind) :=
  (List.range (bound k)).all fun x => (branches k).all fun d =>
    decide (taken c k x d.1 = some d.2.2.2)

def needs : Kind → List Nat
  | .out => [1566,1569,1572,1575,1582,1588,1590,1597]
  | .kv => [743,2651]
  | _ => []

def accepts (c : Code) (k : Kind) (l : Reconverge.Labels) :=
  window c k && evalAll c k &&
    (needs k).all fun i => decide (Reconverge.label l i = .full)

def agrees (c : Code) (k : Kind) :=
  ∀ x, x < bound k → ∀ d ∈ branches k, taken c k x d.1 = some d.2.2.2

def maskOpen (k : Kind) (a x w : Nat) :=
  (List.range 64).any fun lane => decide (baseRow k a x + CausalTail.row (64*w+lane) < 129)

theorem mask (k a x w) : maskOpen k a x w = active k a x w := by
  apply Bool.eq_iff_iff.mpr
  simp only [maskOpen,List.any_eq_true,List.mem_range,decide_eq_true_eq,wave]

-- The transition reads the predicted bit, not the expected bit in
-- Decision. Its target comes from the SOPP graph in CausalPath.
def allows (c : Code) (k : Kind) (x w i j : Nat) :=
  ((branches k).all fun d =>
    i != d.1 || (taken c k x d.1).any fun b => j == (if b then d.2.2.1 else i+1)) && side k x w i j &&
  (List.range (groups k)).all fun a =>
    i != gate k a || j == (if maskOpen k a x w then i+1 else stop k a)

theorem projects {c k x} (h : agrees c k) (hx : x < bound k) (w i j : Nat) :
    allows c k x w i j = permitted k x w i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [allows,permitted,nonempty,Bool.and_eq_true,List.all_eq_true,mask,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  apply and_congr_left'
  apply and_congr_left'
  apply forall_congr'
  intro d
  apply forall_congr'
  intro mem
  rw [h x hx d mem]
  rcases d with ⟨p,code,target,b⟩
  simp only [Option.any_some,beq_iff_eq]

inductive Run (c : Code) (g : Sync.Graph) (k : Kind) (x w : Nat) : Nat → List Nat → Prop
  | start : Run c g k x w 0 []
  | next {i j n xs} (prior : Run c g k x w i xs) (node : g[i]? = some n)
      (edge : Exec.Edges n j) (act : allows c k x w i j = true) : Run c g k x w j (i::xs)

theorem walk {c k x} (h : agrees c k) (hx : x < bound k) (g w i xs) :
    Run c g k x w i xs ↔ Walk g k x w i xs := by
  constructor
  · intro run
    induction run with
    | start => exact .start
    | next _ n e a ih => exact .next ih n e (by rw [← projects h hx]; exact a)
  · intro p
    induction p with
    | start => exact .start
    | next _ n e a ih => exact .next ih n e (by rw [projects h hx]; exact a)

def Certified (c : Code) (k : Kind) (bs : List WidePack.Group) :=
  agrees c k ∧ window c k = true ∧ ∃ g, Sync.graph c = some g ∧
    (∀ pc ∈ needs k, ∀ s, Reconverge.Reaches c g pc s → s.active = -1) ∧
    (∀ x w, x < bound k → w < 4 → ∃ i xs, Run c g k x w i xs ∧ g[i]? = some .halt) ∧
    ∀ x w i xs, x < bound k → Run c g k x w i xs → g[i]? = some .halt →
      WidePack.Arrive g i xs ∧
      ∀ a, a < groups k → ∃ b, bs[a]? = some b ∧
        (∀ j ∈ xs, clean c j = true) ∧
        ∀ (slot : Nat) (r : Pack.Route), b.routes[slot]? = some r →
          xs.count r.store = (maskOpen k a x w).toNat

theorem certify {c k l bs} (ok : accepts c k l = true)
    (m : Reconverge.accepts c l = true) (p : CausalPath.Certified c k bs) : Certified c k bs := by
  obtain ⟨g,graph,_,feas,count⟩ := p
  simp only [accepts,evalAll,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have h : agrees c k := ok.1.2
  refine ⟨h,ok.1.1,g,graph,?_,?_,?_⟩
  · intro pc mem s reach
    simp only [Reconverge.accepts,graph] at m
    have inv := Reconverge.invariant m reach
    rw [ok.2 pc mem] at inv
    exact inv
  · intro x w hx hw
    obtain ⟨i,xs,path,halt⟩ := feas x w hx hw
    exact ⟨i,xs,(walk h hx g w i xs).mpr path,halt⟩
  intro x w i xs hx run halt
  have path := (walk h hx g w i xs).mp run
  refine ⟨arrive path,?_⟩
  intro a ha
  obtain ⟨b,hb,_,_,vis⟩ := count a ha
  have v := vis _ _ _ _ path halt
  rw [mask]
  exact ⟨b,hb,v⟩

def edits : Kind → List Nat
  | .out => [190,191,194,195,196,197,198,199,200,201,202,203,204,206,208,209,211,1712,1713] ++ statOperands.map Prod.fst
  | .dq => q0 ++ q1 ++ [144,468,1863,1876,1978,2082,2412,3723,3724]
  | .kv => kv1 ++ [165,166,174,177,178,179,180,515,516,520,522,527,532,534,539,540,
        541,743,2033,2145,2147,2149,2150,2151,2152,2455,2465,2470,2472,2476,
        2478,2480,2482,2483,2484,2651]

def rejects (c : Code) (k : Kind) :=
  (edits k).all (fun i => !evalAll (c.set! i 0xbf800000) k) &&
  !window (c.set! (match k with | .out => 17 | .dq => 27 | .kv => 31) 0xbf800000) k

#print axioms certify

end Hcu.Attention.CausalChoice
