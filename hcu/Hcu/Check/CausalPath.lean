import Hcu.Check.CausalGrid

namespace Hcu.Attention.CausalPath
open Raw

inductive Kind | out | dq | kv deriving DecidableEq, Repr

-- PC, encoded SOPP word, branch target, taken on nonempty causal rows.
abbrev Decision := Nat × Nat × Nat × Bool
def branches : Kind → List Decision
  | .out => [(193,0xbf850905,1871,false),(212,0xbf84083f,1713,false),
             (1574,0xbf860019,1600,false),(1577,0xbf860003,1581,false),
             (1583,0xbf840003,1587,true),(1589,0xbf85000c,1602,false),
             (1592,0xbf86000f,1608,false),(1598,0xbf85000b,1610,false),
             (1714,0xbf8600b1,1871,true)]
  | .dq => [(145,0xbf8509b9,1971,false),(511,0xbf84077f,1864,false),
            (1877,0xbf860078,1971,true),(1979,0xbf85096f,3805,false),
            (2083,0xbf8508f2,3805,false),(2418,0xbf840726,3724,false),
            (3725,0xbf86005e,3805,true)]
  | .kv => [(173,0xbf8509a0,2026,false),(545,0xbf8500f2,743,true),
            (744,0xbf8606fb,2026,false),(2035,0xbf850989,3907,false),
            (2146,0xbf850901,3907,false),(2491,0xbf8500ba,2651,true),
            (2652,0xbf8606c8,3907,false)]

def matchBranch (c : Code) (g : Sync.Graph) (d : Decision) :=
  let (i,w,target,_) := d
  c[i]? == some w && decide (g[i]? = some (Sync.Node.edge (i+1) target))

-- Only require a branch decision when its PC is actually reached.
def nonempty (k : Kind) (i j : Nat) :=
  (branches k).all fun d =>
    let (p,_,target,taken) := d
    i != p || j == (if taken then target else i+1)

-- Exclusion certificates, not inputs to Walk. In KV, two slow paths
-- after s_endpgm have backward edges into the second zero-fill arm.
def ordinary : Kind → Nat → Bool
  | .out, i => i ≤ 1714 || 1871 ≤ i
  | .dq, i => (i ≤ 1877 || 1971 ≤ i) && (i ≤ 3725 || 3805 ≤ i)
  | .kv, i => (i ≤ 545 || 743 ≤ i) && (i ≤ 2491 || 2651 ≤ i) && i ≤ 3907

def groups : Kind → Nat | .out => 1 | _ => 4
def site (k : Kind) (a : Nat) := CausalGrad.site (k == .dq) a
-- Only arm zero packs BF16 in the forward function. Index one is
-- reserved for the separately checked FP32 statistic.
def gate (k : Kind) (a : Nat) := if k == .out then (if a == 1 then 1616 else 1638)
  else CausalGrad.gate (site k a)
def stop (k : Kind) (a : Nat) := if k == .out then (if a == 1 then 1636 else 1711)
  else CausalGrad.stop (site k a)

-- Wave-level EXEC test. Each work item still needs the per-lane predicate.
def baseRow (k : Kind) (a x : Nat) :=
  let s := site k a
  if k == .out then CausalTail.startRow x
  else CausalGrid.origin s.q s.alt x + CausalGrad.bias s

def active (k : Kind) (a x wave : Nat) :=
  decide (baseRow k a x + 16*wave < 129)

theorem wave {k a x wave} :
    active k a x wave = true ↔
      ∃ lane, lane < 64 ∧ baseRow k a x + CausalTail.row (64*wave+lane) < 129 := by
  simp only [active,decide_eq_true_eq,CausalTail.row]
  constructor
  · intro h; exact ⟨0,by decide,by omega⟩
  · rintro ⟨l,hl,h⟩; omega

-- The LSE store uses a separate EXECZ. Its first 16 lanes cover
-- the same rows as all 64 lanes of the BF16 output branch.
-- Two input windows in dQ. The second load follows a complemented
-- compare mask. Branches bypass just the shift and GLOBAL_LOAD.
def statGate (openAt : Bool → Bool → Bool) (i j : Nat) :=
  match i with
  | 636 => j == (if openAt false false then 637 else 639)
  | 649 => j == (if openAt false true then 650 else 652)
  | 2527 => j == (if openAt true false then 2528 else 2530)
  | 2540 => j == (if openAt true true then 2541 else 2543)
  | _ => true

def statOpen (w : Nat) (alt snd : Bool) :=
  decide (128*alt.toNat + 64*snd.toNat + 16*w < 129)

def side (k : Kind) (x w i j : Nat) :=
  match k with
  | .out => i != 1616 || j == (if active .out 0 x w then i+1 else 1636)
  | .dq => statGate (statOpen w) i j
  | .kv => true

-- All other branch outcomes are free. In particular, we never choose a
-- trip count or an order of waves to generate a trace.
def permitted (k : Kind) (x w i j : Nat) :=
  nonempty k i j && side k x w i j && (List.range (groups k)).all fun a =>
    i != gate k a || j == (if active k a x w then i+1 else stop k a)

inductive Walk (g : Sync.Graph) (k : Kind) (x w : Nat) : Nat → List Nat → Prop
  | start : Walk g k x w 0 []
  | next {i j n xs} (prior : Walk g k x w i xs) (node : g[i]? = some n)
      (edge : Exec.Edges n j) (ok : permitted k x w i j = true) :
      Walk g k x w j (i::xs)

theorem arrive {g k x w i xs} (p : Walk g k x w i xs) : WidePack.Arrive g i xs := by
  induction p with
  | start => exact .start
  | next _ node edge _ ih => exact .next ih node edge

-- For each gate check two local invariants. If open, every edge
-- respects a single traversal of the entire store interval. If closed,
-- the interval is unreachable. Both exclude the zero-store PCs.
def allowed (k : Kind) (a : Nat) (on : Bool) (i : Nat) :=
  ordinary k i && (on || i ≤ gate k a || stop k a ≤ i)

def flow (k : Kind) (a : Nat) (on : Bool) (i j : Nat) :=
  allowed k a on j &&
  if !on then true
  else if i ≤ gate k a then decide (j ≤ gate k a + 1)
  else if i < stop k a then decide (j = i+1)
  else decide (stop k a ≤ j)

def test (k : Kind) (a : Nat) (on : Bool) (i j : Nat) :=
  !(nonempty k i j && (i != gate k a || j == (if on then i+1 else stop k a))) ||
    flow k a on i j

def clean (c : Code) (i : Nat) := fst c i / 4096 != 0xdc7c8

def good (c : Code) (k : Kind) (a : Nat) (on : Bool) (i : Nat) (n : Sync.Node) :=
  !allowed k a on i || (clean c i &&
    match n with
    | .halt => decide (stop k a ≤ i)
    | .barrier j => test k a on i j
    | .edge j l => test k a on i j && test k a on i l)

def check (c : Code) (g : Sync.Graph) (k : Kind) (a : Nat) (on : Bool) :=
  allowed k a on 0 && (List.range (Array.size g)).all fun i => good c k a on i g[i]!

def groupOK (c : Code) (g : Sync.Graph) (k : Kind) (a : Nat) (b : WidePack.Group) :=
  fst c (gate k a) / 65536 == 0xbf88 &&
  decide (g[gate k a]? = some (.edge (gate k a+1) (stop k a))) &&
  b.routes.toList.all (fun r => decide (gate k a < r.store ∧ r.store < stop k a)) &&
  check c g k a true && check c g k a false

def accepts (c : Code) (k : Kind) (bs : List WidePack.Group) :=
  bs.length == groups k && (Sync.graph c).any fun g =>
    (branches k).all (matchBranch c g) &&
    (List.range (groups k)).all fun a => bs[a]?.any (groupOK c g k a)

theorem localRule {c g k a on i n} (ck : check c g k a on = true)
    (node : g[i]? = some n) (live : allowed k a on i = true) :
    clean c i = true ∧
    (match n with
    | .halt => decide (stop k a ≤ i)
    | .barrier j => test k a on i j
    | .edge j l => test k a on i j && test k a on i l) = true := by
  obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ck
  have ok := ck.2 i lt
  rw [getElem!_pos g i lt,eq] at ok
  cases n <;> simpa only [good,live,Bool.not_true,Bool.false_or,Bool.and_eq_true] using ok

theorem nextFlow {c g k a x w i j n}
    (ck : check c g k a (active k a x w) = true) (ha : a < groups k ∨ k = .out ∧ a = 1)
    (node : g[i]? = some n) (live : allowed k a (active k a x w) i = true)
    (e : Exec.Edges n j) (ok : permitted k x w i j = true) :
    flow k a (active k a x w) i j = true := by
  have next := (localRule ck node live).2
  have h : test k a (active k a x w) i j = true := by
    cases n with
    | halt => contradiction
    | barrier l => change j = l at e; subst j; exact next
    | edge l r =>
      change j = l ∨ j = r at e
      rcases e with rfl|rfl
      · exact (Bool.and_eq_true _ _ |>.mp next).1
      · exact (Bool.and_eq_true _ _ |>.mp next).2
  simp only [permitted,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have dd : (i != gate k a || j == (if active k a x w then i+1 else stop k a)) = true := by
    rcases ha with inside | ⟨rfl,rfl⟩
    · exact ok.2 a inside
    change (i != 1616 || j == (if active .out 0 x w then i+1 else 1636)) = true
    exact ok.1.2
  simpa only [test,ok.1.1,dd,Bool.and_true,Bool.not_true,Bool.false_or] using h

def seen (on : Bool) (p i : Nat) := if on = true ∧ p < i then 1 else 0

theorem tick {k a on i j p} (src : allowed k a on i = true)
    (f : flow k a on i j = true) (lo : gate k a < p) (hi : p < stop k a) :
    seen on p i + (if i = p then 1 else 0) = seen on p j := by
  cases on
  · simp [allowed] at src
    have : i ≠ p := by omega
    simp [seen,this]
  · simp only [flow,Bool.and_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte] at f
    have ord := f.2
    simp only [seen,true_and]
    split at ord
    · simp only [decide_eq_true_eq] at ord
      (repeat' split) <;> omega
    · split at ord <;> simp only [decide_eq_true_eq] at ord <;> (repeat' split) <;> omega

theorem invariant {c g k a x w i xs} (ck : check c g k a (active k a x w) = true)
    (ha : a < groups k ∨ k = .out ∧ a = 1) (path : Walk g k x w i xs) :
    allowed k a (active k a x w) i = true ∧ (∀ j ∈ xs, clean c j = true) ∧
    ∀ p, gate k a < p → p < stop k a → xs.count p = seen (active k a x w) p i := by
  induction path with
  | start =>
    refine ⟨(Bool.and_eq_true _ _ |>.mp ck).1,by simp,?_⟩
    intro p _ _
    simp [seen]
  | @next i j n xs prior node e ok ih =>
    have f := nextFlow ck ha node ih.1 e ok
    refine ⟨(Bool.and_eq_true _ _ |>.mp f).1,?_,?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|mem
      · exact (localRule ck node ih.1).1
      · exact ih.2.1 l mem
    intro p lo hi
    simp only [List.count_cons,beq_iff_eq,ih.2.2 p lo hi]
    exact tick ih.1 f lo hi

def Visits (c : Code) (g : Sync.Graph) (k : Kind) (a : Nat) (b : WidePack.Group) :=
  ∀ x w i xs, Walk g k x w i xs → g[i]? = some .halt →
    (∀ j ∈ xs, clean c j = true) ∧
    ∀ (slot : Nat) (r : Pack.Route), b.routes[slot]? = some r → xs.count r.store = (active k a x w).toNat

theorem visits {c g k a b} (ok : groupOK c g k a b = true) (ha : a < groups k) :
    Visits c g k a b := by
  intro x w i xs path halt
  simp only [groupOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have ck : check c g k a (active k a x w) = true := by
    cases active k a x w
    · exact ok.2
    · exact ok.1.2
  obtain ⟨live,clr,cnt⟩ := invariant ck (.inl ha) path
  have last : stop k a ≤ i := of_decide_eq_true (localRule ck halt live).2
  refine ⟨clr,?_⟩
  intro slot r hr
  obtain ⟨lo,hi⟩ := ok.1.1.2 r (by
    obtain ⟨lt,e⟩ := getElem?_eq_some_iff.mp hr
    exact List.mem_iff_getElem.mpr ⟨slot,by simpa using lt,by simpa using e⟩)
  rw [cnt _ lo hi]
  have lt : r.store < i := by omega
  cases active k a x w <;> simp [seen,lt]

-- Find a path only to establish non-vacuity. This search is not used
-- in the invariant for arbitrary paths. Prefer a forward branch.
def bound : Kind → Nat | .out => 3 | .dq => 1 | .kv => 2
def search (g : Sync.Graph) (k : Kind) (x w : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1,i =>
    match g[i]? with
    | none => false
    | some .halt => true
    | some (.barrier j) => permitted k x w i j && search g k x w fuel j
    | some (.edge j l) =>
      let d := if (j ≤ l && permitted k x w i l) || !permitted k x w i j then l else j
      permitted k x w i d && search g k x w fuel d

def paths (g : Sync.Graph) (k : Kind) := (List.range (bound k)).all fun x =>
  (List.range 4).all fun w => search g k x w (2*g.size) 0

theorem found {g k x w fuel i xs} (h : search g k x w fuel i = true)
    (p : Walk g k x w i xs) : ∃ j ys, Walk g k x w j ys ∧ g[j]? = some .halt := by
  induction fuel generalizing i xs with
  | zero => simp [search] at h
  | succ fuel ih =>
    rw [search] at h
    cases hit : g[i]? with
    | none => simp [hit] at h
    | some n =>
      rw [hit] at h
      cases n with
      | halt => exact ⟨i,xs,p,hit⟩
      | barrier j =>
        obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
        exact ih b (.next p hit rfl a)
      | edge j l =>
        let d := if (j ≤ l && permitted k x w i l) || !permitted k x w i j then l else j
        have edge : Exec.Edges (.edge j l) d := by
          unfold d; split
          · exact .inr rfl
          · exact .inl rfl
        obtain ⟨a,b⟩ := (Bool.and_eq_true (permitted k x w i d) (search g k x w fuel d)).mp h
        exact ih b (.next p hit edge a)

def valid (c : Code) (k : Kind) (bs : List WidePack.Group) :=
  accepts c k bs && (Sync.graph c).any (fun g => paths g k)

-- Replay guards and integrity independently of the artifact digest.
-- An added edge from the entry bypassing all output sites must
-- invalidate the certificate even if the stores themselves are intact.
def rejects (c : Code) (k : Kind) :=
  (Sync.graph c).any fun g =>
    (branches k).all (fun d => !matchBranch (c.set! d.1 0xbf800000) g d) &&
    (List.range (groups k)).all fun a =>
      !check c (g.set! 0 (.edge 1 (stop k a))) k a true &&
      !check c (g.set! (stop k a) (.edge (stop k a+1) (gate k a+1))) k a true &&
      !check (c.set! (gate k a+1) 0xdc7c8000) g k a true

def Certified (c : Code) (k : Kind) (bs : List WidePack.Group) :=
  ∃ g, Sync.graph c = some g ∧
    (∀ d ∈ branches k, matchBranch c g d = true) ∧
    (∀ x w, x < bound k → w < 4 → ∃ i xs, Walk g k x w i xs ∧ g[i]? = some .halt) ∧
    ∀ a, a < groups k → ∃ b, bs[a]? = some b ∧
      fst c (gate k a) / 65536 = 0xbf88 ∧
      g[gate k a]? = some (.edge (gate k a+1) (stop k a)) ∧ Visits c g k a b

theorem certify {c k bs} (ok : valid c k bs = true) : Certified c k bs := by
  cases graph : Sync.graph c with
  | none => simp [valid,graph] at ok
  | some g =>
    simp only [valid,accepts,paths,Bool.and_eq_true,graph,Option.any_some,
      List.all_eq_true,List.mem_range] at ok
    refine ⟨g,graph,ok.1.2.1,fun x w hx hw => found (ok.2 x hx w hw) .start,?_⟩
    intro a ha
    have good := ok.1.2.2 a ha
    cases eq : bs[a]? with
    | none => simp [eq] at good
    | some b =>
      have h : groupOK c g k a b = true := by simpa [eq] using good
      have v := visits h ha
      simp only [groupOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      exact ⟨b,rfl,h.1.1.1.1,h.1.1.1.2,v⟩

def grad (q : Bool) := if q then Kind.dq else Kind.kv

theorem gradientWave {q v r} (a : CausalGrid.Active q v r) :
    active (grad q) (CausalGrid.groupIndex r) r.x (r.tid/64) = true := by
  have h := a.2.2.2.2.2.2
  have eq : baseRow (grad q) (CausalGrid.groupIndex r) r.x = CausalGrid.blockRow q r := by
    unfold baseRow grad site CausalGrid.blockRow CausalGrid.groupIndex CausalGrid.visit CausalGrad.site
    cases q <;> cases r.alt <;> cases r.second <;> rfl
  simp only [active,eq,decide_eq_true_eq]
  unfold CausalGrid.row CausalTail.row at h
  omega

-- In particular, the store PC bound by the address proof has count 1
-- on the actual wave of every active lane. No arm-entry premise.
theorem gradient {c bs q v r i xs g pc} (h : Certified c (grad q) bs)
    (a : CausalGrid.Active q v r) (st : CausalGrid.Stores bs r pc)
    (graph : Sync.graph c = some g) (path : Walk g (grad q) r.x (r.tid/64) i xs)
    (endp : g[i]? = some .halt) : xs.count pc = 1 := by
  obtain ⟨g',eq,_,_,ok⟩ := h
  rw [graph] at eq
  cases eq
  have lim : CausalGrid.groupIndex r < groups (grad q) := by
    unfold CausalGrid.groupIndex
    cases q <;> cases r.alt <;> cases r.second <;> decide
  obtain ⟨b',hb,_,_,visit⟩ := ok _ lim
  obtain ⟨b,p,bp,rp,rfl⟩ := st
  rw [bp] at hb
  cases hb
  rw [(visit _ _ _ _ path endp).2 _ _ rp,gradientWave a]
  rfl

theorem output {c bs b p h z t slot half i xs g} (ok : Certified c .out bs)
    (a : CausalTail.Active h z t slot half)
    (bp : bs[0]? = some b) (rp : b.routes[slot]? = some p)
    (graph : Sync.graph c = some g) (path : Walk g .out z (t/64) i xs)
    (endp : g[i]? = some .halt) : xs.count p.store = 1 := by
  obtain ⟨g',eq,_,_,pass⟩ := ok
  rw [graph] at eq
  cases eq
  obtain ⟨b',hb,_,_,visit⟩ := pass 0 (by decide)
  rw [bp] at hb
  cases hb
  obtain ⟨_,hz,ht,_,_,live⟩ := a
  have lt := (CausalTail.live hz ht).mp live
  have en : active .out 0 z (t/64) = true := by
    change decide (CausalTail.startRow z + 16*(t/64) < 129) = true
    unfold CausalTail.logical CausalTail.row at lt
    exact decide_eq_true (by omega)
  rw [(visit _ _ _ _ path endp).2 _ _ rp,en]
  rfl

#print axioms certify
#print axioms gradient
#print axioms output

end Hcu.Attention.CausalPath
