import Hcu.Check.FinalCell

namespace Hcu.Attention.MaskGate
open Raw CausalFlow WidePack StoreValue CausalPath
open CausalGrad (loadSlot saveSlot)

-- A lane bit occupies one of two SGPRs, or one of two spill slots in
-- v238 (dQ) / v213 (dK,dV). Follow it across the actual control graph.
def safe (k : Kind) (c : Code) :=
  if k == .out then CausalTail.protectedReg c else CausalGrad.safe (k == .dq) c
def need (k : Kind) :=
  if k == .out then CausalTail.need else CausalGrad.need (k == .dq)
def link (k : Kind) := CausalTail.Path.valid CausalTail.defines (need k) (safe k)
def spill (k : Kind) := if k == .dq then 238 else 213

-- Semantics of a selected bit of the file. For a fixed lane, a scalar
-- location r means bit lane%32 of s[r]. 512+j denotes the same bit
-- of the DWORD residing in spill lane j.
abbrev Bits := Hist → Nat → Bool
abbrev Test := Nat → Hist → Nat → Nat → Bool
abbrev pair (s : Nat) := s < 104 ∧ s%2 = 0

structure Sem (k : Kind) (c : Code) (g : Sync.Graph) (half : Nat)
    (bits : Bits) (active : Hist → Bool) (test : Test) : Prop where
  recon : ∀ p x, Arrive g p x → ∃ s, Reconverge.Reaches c g p s ∧
    (s.active = -1 → active x = true)
  frame : ∀ p x r, (r < 104 ∨ (k ≠ .out ∧ 512 ≤ r ∧ r < 576)) → Arrive g p x → safe k c p r = true → bits (p::x) r = bits x r
  cmp : ∀ p x d a v, pair d → a < 104 → v < 256 → Arrive g p x → c[p]? = some (CausalGrad.cmp d a v) →
    bits (p::x) (d+half) = (active x && test p x a v)
  copy : ∀ p x d, pair d → Arrive g p x → c[p]? = some (0xbe80017e + 65536*d) →
    bits (p::x) (d+half) = active x
  save : ∀ p x j s, k ≠ .out → j < 64 → s < 104 → Arrive g p x → c[p]? = some (saveSlot (spill k) j s) →
    bits (p::x) (512+j) = bits x s
  load : ∀ p x j d, k ≠ .out → j < 64 → d < 104 → Arrive g p x → c[p]? = some (loadSlot (spill k) j d) →
    bits (p::x) d = bits x (512+j)
  both : ∀ p x d a b, pair d → pair a → pair b → Arrive g p x → c[p]? = some (0x86800000+65536*d+256*b+a) →
    bits (p::x) (d+half) = (bits x (a+half) && bits x (b+half))
  mov : ∀ p x s, pair s → Arrive g p x → c[p]? = some (0xbefe0100+s) →
    active (p::x) = bits x (s+half)
  narrow : ∀ p x d s, pair d → pair s → Arrive g p x → c[p]? = some (0xbe802000+65536*d+s) →
    active (p::x) = (active x && bits x (s+half))

variable {k : Kind} {c : Code} {g : Sync.Graph} {l : Reconverge.Labels}
  {half p j r : Nat} {bits : Bits} {active : Hist → Bool} {test : Test} {x : Hist}

theorem transfer (sem : Sem k c g half bits active test)
    (ok : link k c g (p,j,r) = true)
    (valid : r < 104 ∨ (k ≠ .out ∧ 512 ≤ r ∧ r < 576)) (arr : Arrive g j x) :
    ∃ y, Arrive g p y ∧ (p::y) <:+ x ∧ bits x r = bits (p::y) r := by
  obtain ⟨i,more,y,defn,cut,stable⟩ :=
    CausalTail.Path.reaching CausalTail.defines (need k) (safe k) ok x arr
  simp only [CausalTail.defines,beq_iff_eq] at defn
  subst i
  subst x
  refine ⟨y,?_⟩
  clear ok
  change ∀ i ∈ more, safe k c i r = true at stable
  induction more generalizing j with
  | nil =>
    cases arr with
    | next prev _ _ => exact ⟨prev,List.suffix_rfl,rfl⟩
  | cons i more ih =>
    cases arr with
    | next prev _ _ =>
      obtain ⟨a,suf,b⟩ := ih prev (fun m hm => stable m (by simp [hm]))
      exact ⟨a,suf.trans (List.suffix_cons _ _),(sem.frame i _ r valid prev (stable i (by simp))).trans b⟩

def full (l : Reconverge.Labels) (p : Nat) :=
  decide (Reconverge.label l p = .full)

theorem enabled (sem : Sem k c g half bits active test)
    (wave : Reconverge.ok c g l = true) (checked : full l p = true) (arr : Arrive g p x) :
    active x = true := by
  obtain ⟨s,reach,live⟩ := sem.recon p x arr
  have h := Reconverge.invariant wave reach
  simp only [full,decide_eq_true_eq] at checked
  rw [checked] at h
  exact live h

-- For direct SAVEEXEC, old names the destination pair. For the spill
-- path, old names the copy of EXEC used by the later scalar AND.
inductive Route
  | direct (src : Nat)
  | spilled (pc slot : Nat)
  deriving Repr, DecidableEq

structure Site where
  cmp : Nat
  a : Nat
  v : Nat
  old : Nat
  endPC : Nat
  route : Route
  deriving Repr, DecidableEq

def site (k : Kind) (i : Nat) : Site :=
  match k with
  | .out => ⟨291,37,66,2,1638,.direct 0⟩
  | .dq =>
    match i with
    | 0 => ⟨530,1,6,4,1645,.spilled 532 49⟩
    | 1 => ⟨558,1,6,4,1756,.spilled 560 51⟩
    | 2 => ⟨2421,12,6,4,3509,.direct 2⟩
    | _ => ⟨2450,12,6,2,3616,.direct 0⟩
  | .kv => if i < 2 then ⟨750,0,153,0,1803,.spilled 907 61⟩
           else ⟨2658,0,152,6,3688,.direct 0⟩

def cmpAt (l : Reconverge.Labels) (c : Code) (s : Site) (d : Nat) :=
  decide (pair d ∧ s.a < 104 ∧ s.v < 256) && full l s.cmp &&
    c[s.cmp]? == some (CausalGrad.cmp d s.a s.v)

def direct (l : Reconverge.Labels) (k : Kind) (c : Code) (g : Sync.Graph)
    (s : Site) (h r : Nat) :=
  cmpAt l c s r && link k c g (s.cmp,s.endPC-1,r+h) &&
  full l (s.endPC-1) && c[s.endPC-1]? == some (0xbe802000+65536*s.old+r)

def spilled (l : Reconverge.Labels) (k : Kind) (c : Code) (g : Sync.Graph)
    (s : Site) (h p lane : Nat) :=
  let e := s.endPC
  decide (k ≠ .out ∧ lane+h < 64 ∧ 5 ≤ e) && cmpAt l c s 12 &&
    link k c g (s.cmp,p+h,12+h) &&
    c[p+h]? == some (saveSlot (spill k) (lane+h) (12+h)) &&
    link k c g (p+h,e-4+h,512+(lane+h)) &&
    c[e-4+h]? == some (loadSlot (spill k) (lane+h) (6+h)) &&
    link k c g (e-4+h,e-2,6+h) &&
    full l (e-5) && c[e-5]? == some (0xbe80017e+65536*s.old) &&
    link k c g (e-5,e-2,s.old+h) &&
    c[e-2]? == some (0x86860600+s.old) &&
    link k c g (e-2,e-1,6+h) && c[e-1]? == some 0xbefe0106

def check (l : Reconverge.Labels) (k : Kind) (c : Code) (g : Sync.Graph)
    (s : Site) (h : Nat) :=
  decide (pair s.old ∧ 0 < s.endPC) && linearIn g (s.endPC-1) s.endPC &&
    match s.route with
    | .direct r => direct l k c g s h r
    | .spilled p lane => spilled l k c g s h p lane

variable {s : Site} {d : Nat}

theorem compared (sem : Sem k c g half bits active test) (wh : half < 2)
    (wave : Reconverge.ok c g l = true)
    (ok : cmpAt l c s d = true) (h : link k c g (s.cmp,j,d+half) = true)
    (arr : Arrive g j x) :
    ∃ y, Arrive g s.cmp y ∧ (s.cmp::y) <:+ x ∧ bits x (d+half) = test s.cmp y s.a s.v := by
  simp only [cmpAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd,a,v⟩,label⟩,word⟩ := ok
  obtain ⟨y,atCmp,suf,val⟩ := transfer sem h (Or.inl (by unfold pair at hd; omega)) arr
  refine ⟨y,atCmp,suf,?_⟩
  rw [val,sem.cmp _ _ _ _ _ hd a v atCmp word,enabled sem wave label atCmp,Bool.true_and]

theorem reload {p lane : Nat}
    (sem : Sem k c g half bits active test) (wh : half < 2)
    (wave : Reconverge.ok c g l = true)
    (old : pair s.old) (ok : spilled l k c g s half p lane = true)
    (arr : Arrive g (s.endPC-1) x) :
    ∃ y, Arrive g s.cmp y ∧ (s.cmp::y) <:+ ((s.endPC-1)::x) ∧ active ((s.endPC-1)::x) = test s.cmp y s.a s.v := by
  simp only [spilled,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨other,hl,_⟩,cmp⟩,pre⟩,save⟩,via⟩,load⟩,new⟩,label⟩,copy⟩,keep⟩,both⟩,last⟩,mov⟩ := ok
  obtain ⟨atAnd,path,toAnd,out⟩ := transfer sem last (Or.inl (by omega)) arr
  obtain ⟨atCopy,done,_,a⟩ := transfer sem keep (Or.inl (by unfold pair at old; omega)) path
  obtain ⟨atLoad,read,toLoad,b⟩ := transfer sem new (Or.inl (by omega)) path
  obtain ⟨atSave,written,toSave,t⟩ := transfer sem via (Or.inr ⟨other,by omega,by omega⟩) read
  obtain ⟨y,atCmp,suf,hit⟩ := compared sem wh wave cmp pre written
  have sub : (s.cmp::y) <:+ atLoad := suf.trans ((List.suffix_cons _ _).trans toSave)
  have prev : (s.cmp::y) <:+ atAnd := sub.trans ((List.suffix_cons _ _).trans toLoad)
  have endp : (s.cmp::y) <:+ x := prev.trans ((List.suffix_cons _ _).trans toAnd)
  refine ⟨y,atCmp,endp.trans (List.suffix_cons _ _),?_⟩
  rw [sem.mov _ _ 6 (by decide) arr mov,out,
    sem.both _ _ 6 s.old 6 (by decide) old (by decide) path (by
      rw [show 0x86800000+65536*6+256*6+s.old = 0x86860600+s.old by omega]; exact both),
    a,sem.copy _ _ _ old done copy,enabled sem wave label done,Bool.true_and,
    b,sem.load _ _ _ _ other hl (by omega) read load,t,
    sem.save _ _ _ _ other hl (by omega) written save,hit]

theorem follows (sem : Sem k c g half bits active test) (wh : half < 2)
    (wave : Reconverge.ok c g l = true) (ok : check l k c g s half = true)
    (arr : Arrive g s.endPC x) :
    ∃ y, Arrive g s.cmp y ∧ (s.cmp::y) <:+ x ∧ active x = test s.cmp y s.a s.v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨old,pos⟩,lin⟩,rule⟩ := ok
  have win := window (mode := .ordinary) lin ⟨arr,trivial⟩
  have path := (win.1 _ (Nat.le_refl _) (by omega)).1
  have eq := win.2 _ (Nat.le_refl _) (by omega)
  rw [show s.endPC-1+1 = s.endPC by omega] at eq
  change x.drop (s.endPC-s.endPC) = _ at eq
  rw [Nat.sub_self,List.drop_zero] at eq
  rw [eq]
  cases tag : s.route with
  | spilled p lane =>
    rw [tag] at rule
    exact reload sem wh wave old rule path
  | direct r =>
    rw [tag] at rule
    simp only [direct,Bool.and_eq_true,beq_iff_eq] at rule
    obtain ⟨⟨⟨cmp,dep⟩,label⟩,word⟩ := rule
    obtain ⟨y,atCmp,suf,hit⟩ := compared sem wh wave cmp dep path
    have bound : pair r := by simp only [cmpAt,Bool.and_eq_true,decide_eq_true_eq] at cmp; exact cmp.1.1.1
    exact ⟨y,atCmp,suf.trans (List.suffix_cons _ _),by rw [sem.narrow _ _ _ _ old bound path word,enabled sem wave label path,
      Bool.true_and,hit]⟩

#print axioms follows

def accepts (c : Code) (l : Reconverge.Labels) (k : Kind) :=
  (Sync.graph c).any fun g => (List.range (groups k)).all fun i =>
    let s := site k i
    decide (s.endPC = gate k i) && (List.range 2).all (check l k c g s)

-- The two operand values are obligations at an actual compare visit,
-- never assumptions about EXEC at the branch or the store.
abbrev File := Hist → Nat → Nat

def compare (scalar vector : File) : Test := fun _ y a v =>
  decide (CausalTail.signed (vector y v) < CausalTail.signed (scalar y a))

def Inputs (c : Code) (g : Sync.Graph) (k : Kind) (i lane : Nat) (x : Hist)
    (active : Hist → Bool) (threshold row : Nat) :=
  let s := site k i
  ∃ bits scalar vector, Sem k c g (lane/32) bits active (compare scalar vector) ∧
    ∀ y, Arrive g s.cmp y → (s.cmp::y) <:+ x →
      scalar y s.a = threshold ∧ vector y s.v = row

def Certified (c : Code) (l : Reconverge.Labels) (k : Kind) :=
  accepts c l k = true ∧ ∀ g, Sync.graph c = some g →
    ∀ i lane x active threshold row, i < groups k → lane < 64 →
      Arrive g (gate k i) x → Inputs c g k i lane x active threshold row →
      let s := site k i
      (∃ y, Arrive g s.cmp y ∧ (s.cmp::y) <:+ x) ∧
      active x = decide (CausalTail.signed row < CausalTail.signed threshold)

theorem certify (ok : accepts c l k = true) (wave : Reconverge.accepts c l = true) :
    Certified c l k := by
  refine ⟨ok,?_⟩
  intro g hg i lane x active threshold row hi hl atGate inp
  obtain ⟨bits,scalar,vector,sem,read⟩ := inp
  simp only [Reconverge.accepts,hg] at wave
  simp only [accepts,hg,Option.any_some,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  obtain ⟨pc,arms⟩ := ok i hi
  rw [← pc] at atGate
  obtain ⟨y,path,suf,eq⟩ := follows sem (by omega) wave (arms _ (by omega)) atGate
  obtain ⟨a,b⟩ := read y path suf
  exact ⟨⟨y,path,suf⟩,by simpa only [compare,a,b] using eq⟩

#print axioms certify

-- Only query the def-use edge. Keep the CFG and all other operands.
-- In each pair of controls, changing a neighboring bit container must
-- remain admissible for the tracked low half, clobbering its own must fail.
def isolates (k : Kind) (c : Code) (g : Sync.Graph) (s : Site) :=
  let (pc,edge,good,bad) := match s.route with
    | .direct r =>
      (s.endPC-2,(s.cmp,s.endPC-1,r),0xbe800080+65536*(r+1),0xbe800080+65536*r)
    | .spilled p j =>
      (p+1,(p,s.endPC-4,512+j),saveSlot (spill k) (j+1) 12,saveSlot (spill k) j 13)
  let neighbor := c.setIfInBounds pc good
  let overlap := c.setIfInBounds pc bad
  decide (Sync.graph neighbor = some g ∧ Sync.graph overlap = some g) &&
    link k neighbor g edge && !link k overlap g edge

def edits (c : Code) (k : Kind) :=
  (Sync.graph c).any fun g => (List.range (groups k)).all fun i =>
    isolates k c g (site k i)

end Hcu.Attention.MaskGate
