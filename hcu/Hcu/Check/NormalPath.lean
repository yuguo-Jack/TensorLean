import Hcu.Check.CausalStatistic

namespace Hcu.Attention.NormalPath
open Raw WidePack StoreValue
open CausalStatistic (produces frame)

-- PC 1427 compares a 64-bit parameter with zero. PC 1428 must
-- preserve SCC until PC 1429. A branch rule is needed only on
-- consecutive entries of this execution, not every edge of the CFG.
structure Branch (c : Code) (g : Sync.Graph) (log : List Nat) (f : MaskOperands.File)
    (scc : List Nat → Bool) : Prop where
  nullPair : ∀ y, Arrive g 5 y → c[5]? = some (two 0xc0060f82 0x230) →
    f (5::y) 62 = 0 ∧ f (5::y) 63 = 0
  compare : ∀ y, Arrive g 1427 y → c[1427]? = some 0xbf12803e →
    scc (1427::y) = (f y 62 == 0 && f y 63 == 0)
  mov : ∀ y, Arrive g 1428 y → c[1428]? = some 0xbe8201c1 →
    scc (1428::y) = scc y
  taken : ∀ j y, (j::1429::y) <:+ log → c[1429]? = some 0xbf850053 →
    scc y = true → j ≠ 1430

def guardOK (c : Code) (g : Sync.Graph) :=
  c[5]? == some (two 0xc0060f82 0x230) &&
  c[1427]? == some 0xbf12803e && c[1428]? == some 0xbe8201c1 && c[1429]? == some 0xbf850053 &&
  MaskGate.link .out c g (5,1427,62) && MaskGate.link .out c g (5,1427,63) &&
  linearIn g 1427 1496 && linearIn g 1500 1536

variable {c : Code} {g : Sync.Graph} {log xs : List Nat} {f : MaskOperands.File}
  {scc : List Nat → Bool} {half : Nat} {bits : MaskGate.Bits} {on : List Nat → Bool}

theorem absent (ok : guardOK c g = true) (b : Branch c g log f scc)
    (sem : MaskOperands.Sem .out c g half bits on f)
    (arr : Arrive g 1496 xs) (suffix : (1496::xs) <:+ log) : False := by
  simp only [guardOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨load,cmp⟩,mov⟩,jump⟩,lo⟩,hi⟩,lin⟩,_⟩ := ok
  have win := window (mode:=.ordinary) lin ⟨arr,True.intro⟩
  have at27 := (win.1 1427 (by decide) (by decide)).1
  obtain ⟨l,la,_,le⟩ := MaskOperands.transfer sem lo (by decide) at27
  obtain ⟨h,ha,_,he⟩ := MaskOperands.transfer sem hi (by decide) at27
  have cond := b.compare _ at27 cmp
  rw [le,he,(b.nullPair _ la load).1,(b.nullPair _ ha load).2] at cond
  have yes : scc (history 1496 xs 1429) = true := by
    rw [win.2 1428 (by decide) (by decide),
      b.mov _ (win.1 1428 (by decide) (by decide)).1 mov,
      win.2 1427 (by decide) (by decide),cond]
    rfl
  have tail : history 1496 xs 1431 <:+ log :=
    (List.drop_suffix _ _).trans ((List.suffix_cons _ _).trans suffix)
  rw [win.2 1430 (by decide) (by decide),win.2 1429 (by decide) (by decide)] at tail
  exact b.taken 1430 _ tail jump yes rfl

def Selected (g : Sync.Graph) (f : MaskOperands.File) (xs : List Nat) :=
  ∃ y, (1536::y) <:+ xs ∧
    Window g .ordinary 1500 1536 y ∧ f xs 328 = f (1536::y) 328

theorem selected (ok : guardOK c g = true) (b : Branch c g (1635::xs) f scc)
    (sem : MaskOperands.Sem .out c g half bits on f)
    (arr : Arrive g 1635 xs) (src : CausalStatistic.sourceValue g c xs) :
    Selected g f xs := by
  obtain ⟨p,newer,y,prod,eq,stable,value⟩ := src
  have prior := (MaskOperands.keep (r:=328) sem stable (by decide) (eq ▸ arr : Arrive g 1635 (newer ++ p::y))).1
  have suf : (p::y) <:+ xs := ⟨newer,eq.symm⟩
  simp only [produces,Bool.or_eq_true,beq_iff_eq] at prod
  rcases prod with rfl|rfl
  · exact False.elim (absent ok b sem prior (suf.trans (List.suffix_cons _ _)))
  · exact ⟨y,suf,window ((Bool.and_eq_true _ _).mp ok).2 ⟨prior,True.intro⟩,
      value _ _ _ _ sem⟩

#print axioms selected

-- Two independent bpermute operations exchange a lane's partial
-- denominator within the four lanes for this row. Variable selectors
-- are decoded even on edited code, so wrong operands can be evaluated.
def deps : List CausalTail.Dep :=
  [(517,556,299),(556,570,299),(556,574,299),(556,589,299),(556,594,299),
   (570,575,298),(574,578,296),(574,579,296),(575,588,298),(575,589,298),(575,590,298),(575,594,298),
   (578,588,300),(578,589,300),(579,590,296),(579,594,296),
   (589,592,294),(594,598,296),(592,1500,324),(598,1504,325),(14,1526,49)]

def shuffleSites : List (Nat × Nat) :=
  [(517,two 0xd28c002b 0x100c1),(556,two 0xd28d002b 0x256c1),
   (570,0x265456c0),(574,0x265056bf),(575,0x685454c0),
   (588,0x7d82552c),(589,0x4c592b),(590,0x7d825528),(591,0x68585c11),
   (592,0x24884c82),(593,two 0xd1d30026 0x47e4b27),(594,0x50512b),(598,0x248a5082)]

-- Packed multiplies on O are interleaved with log evaluation. Check
-- the actual destination pair and that none touches the still-live LSE
-- temporaries. v5 and v6 are dead after PC 1521.
def separate (c : Code) (i : Nat) :=
  let w := fst c i
  let r := w%256
  let y := snd c i
  w/256 == 0xd39540 && c[i]? == some (two w y) &&
    y/512 == 0x18026b00/512 && decide (r < 255) &&
    ([21,68,71,72] ++ if i ≤ 1521 then [5,6] else []).all (fun d => d != r && d != r+1)

def ln2 := 0x3f317218
def adjust := 0xc1b17218

def ops : List (Nat × Nat) :=
  [(14,two 0xc00a0c02 0xd4),
   (1500,two 0xd87e0000 0x5004644),
   (1501,two 0xbe8200ff 0x800000),(1502,0xbf8cc07f),(1503,0x20a0b46),
   (1504,two 0xd87e0000 0x6000545),(1505,0xbf8cc07f),(1506,0x20a0d05),
   (1507,0x7c880a02),(1508,0x7e0c4505),(1509,two 0xd04a0002 0x20a80),
   (1510,two 0xd1000007 0x1a94080),(1511,two 0xd1000035 0x9e506),
   (1512,two 0xd2880005 0x20f05),(1513,two 0x7e0c02ff adjust),(1514,0x7e6c0335),
   (1515,0x7e0a4305),(1516,0x880c80),(1518,two 0x7e2a02ff 0x7f800000),
   (1521,two 0x76880aff ln2),(1526,0x76888e31),(1536,two 0xd1000048 0xa2b44)]

def inlineXor (c : Code) (pc base : Nat) : Option Nat := do
  let w ← c[pc]?
  guard (base+128 ≤ w && w < base+192)
  return w-(base+128)

def selectors (c : Code) : Option (Nat × Nat) := do
  guard (shuffleSites.all fun a => c[a.1]? == some a.2)
  return (← inlineXor c 578 0x2a585000, ← inlineXor c 579 0x2a505000)

def operands (c : Code) :=
  (ops.all fun a => c[a.1]? == some a.2) &&
    ([1517,1519,1520,1522,1523,1524,1525] ++ List.range' 1527 9).all (separate c)

def flip (c : Code) := c.setIfInBounds 579 0x2a5050a0

def check (c : Code) (g : Sync.Graph) :=
  guardOK c g && linearIn g 517 598 && (deps.all (CausalTail.valid c g)) &&
    selectors c == some (32,16) && operands c &&
    (Sync.graph (flip c) == some g) && selectors (flip c) == some (32,32)

-- MBCNT with all source bits set counts lanes below the current
-- lane. Selection and shift produce a byte address, not a lane id.
def offset (lane mask : Nat) :=
  let idx := min lane 32 + (lane-32)
  let bound := (idx &&& 64) + 64
  let candidate := (idx &&& 63) ^^^ mask
  (if candidate < bound then candidate else idx) <<< 2

def peer (l d : Nat) := offset l d / 4 % 64

def group (ab : Nat × Nat) (l : Nat) :=
  let r := peer l ab.2
  [l, peer l ab.1, r, peer r ab.1]

def gather {α : Type} (add : α → α → α) (ab : Nat × Nat)
    (values : Nat → α) (l : Nat) :=
  let pair (i : Nat) := add (values i) (values (peer i ab.1))
  add (pair l) (pair (peer l ab.2))

theorem indices (l : Nat) (hl : l < 16) :
    (peer l 32, peer l 16, peer (peer l 16) 32, peer (peer l 32) 32) =
    (l+32,l+16,l+48,l) := by
  suffices ∀ t : Fin 16, (peer t 32, peer t 16, peer (peer t 16) 32, peer (peer t 32) 32) =
      (t.val+32,t.val+16,t.val+48,t.val) from this ⟨l,hl⟩
  decide +kernel

def spike (l j : Nat) := if j = l+16 then 2 else 1

def Coverage (c : Code) :=
  ∃ a b, selectors c = some a ∧ selectors (flip c) = some b ∧
    ∀ l, l < 16 →
      group a l = [l,l+32,l+16,l+48] ∧
      group b l = [l,l+32,l+32,l] ∧
      gather Nat.add a (spike l) l = 5 ∧ gather Nat.add b (spike l) l = 4 ∧
      ∀ (α : Type) (add : α → α → α) (v : Nat → α),
        gather add a v l = add (add (v l) (v (l+32))) (add (v (l+16)) (v (l+48)))

def Checked (c : Code) :=
  ∃ g, Sync.graph c = some g ∧ Sync.graph (flip c) = some g ∧
    operands c = true ∧ (∀ d ∈ deps, CausalTail.Reaching c g d) ∧
    linearIn g 517 598 = true ∧ Coverage c ∧
    ∀ xs f scc half bits on, Branch c g (1635::xs) f scc →
      MaskOperands.Sem .out c g half bits on f → Arrive g 1635 xs →
      CausalStatistic.sourceValue g c xs → Selected g f xs

def accepts (c : Code) := (Sync.graph c).any (check c)

theorem certify (ok : accepts c = true) : Checked c := by
  obtain ⟨g,eq,ok⟩ : ∃ g, Sync.graph c = some g ∧ check c g = true := by
    cases h : Sync.graph c with
    | none => simp [accepts,h] at ok
    | some g => exact ⟨g,rfl,by simpa [accepts,h] using ok⟩
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨passed,linear⟩,links⟩,ab⟩,data⟩,edited⟩,edit⟩ := ok
  refine ⟨g,eq,edited,data,fun d h => CausalTail.reaching (links d h),linear,?_,
    fun _ _ _ _ _ _ => selected passed⟩
  refine ⟨_,_,ab,edit,?_⟩
  intro l hl
  have e := indices l hl
  simp only [Prod.mk.injEq] at e
  obtain ⟨a,b,d,t⟩ := e
  rw [b] at d
  rw [a] at t
  simp only [group,gather,a,b,d,t]
  all_goals simp [spike] <;> omega

#print axioms certify

-- Local semantics of the address producer slice. The compare/select
-- pairs are adjacent, or separated only by instructions that preserve
-- the predicate and operands. Both comparisons are signed DWORDs.
def selectLane (i bound fallback : Nat) :=
  if (i ^^^ 0x80000000) < (bound ^^^ 0x80000000) then i else fallback

structure Index (c : Code) (g : Sync.Graph) (f : MaskOperands.File) (j : Nat) : Prop where
  keep : ∀ p y r, Arrive g p y → CausalTail.protectedReg c p r = true → f (p::y) r = f y r
  lo : ∀ y, Arrive g 517 y → f (517::y) 299 = min j 32
  hi : ∀ y, Arrive g 556 y → f (556::y) 299 = f y 299 + (j-32)
  sub : ∀ y, Arrive g 570 y → f (570::y) 298 = f y 299 &&& 64
  row : ∀ y, Arrive g 574 y → f (574::y) 296 = f y 299 &&& 63
  limit : ∀ y, Arrive g 575 y → f (575::y) 298 = (64 + f y 298) % radix
  xor0 : ∀ y, Arrive g 578 y → f (578::y) 300 = f y 296 ^^^ 32
  xor1 : ∀ y, Arrive g 579 y → f (579::y) 296 = f y 296 ^^^ 16
  sel0 : ∀ y, Arrive g 589 y → f (589::y) 294 = selectLane (f y 300) (f y 298) (f y 299)
  sel1 : ∀ y, Arrive g 594 y → f (594::y) 296 = selectLane (f y 296) (f y 298) (f y 299)
  sh0 : ∀ y, Arrive g 592 y → f (592::y) 324 = (f y 294 <<< 2) % radix
  sh1 : ∀ y, Arrive g 598 y → f (598::y) 325 = (f y 296 <<< 2) % radix

def Links (c : Code) (g : Sync.Graph) := ∀ d ∈ deps, CausalTail.Reaching c g d

variable {j : Nat}

theorem prior (ix : Index c g f j) (links : Links c g)
    {a b r : Nat} (mem : (a,b,r) ∈ deps) (arr : Arrive g b xs) :
    ∃ y, Arrive g a y ∧ f xs r = f (a::y) r := by
  obtain ⟨p,newer,y,eq,cut,safe⟩ := links _ mem xs arr
  simp only [CausalTail.defines,beq_iff_eq] at eq
  subst p
  subst xs
  change ∀ i ∈ newer, CausalTail.protectedReg c i r = true at safe
  clear mem
  induction newer generalizing b with
  | nil =>
    cases arr with
    | next path _ _ => exact ⟨y,path,rfl⟩
  | cons i more ih =>
    cases arr with
    | next path _ _ =>
      obtain ⟨z,tr,same⟩ := ih path (fun n hn => safe n (List.mem_cons_of_mem _ hn))
      exact ⟨_,tr,(ix.keep i _ _ path (safe i (by simp))).trans same⟩

def laneID (j : Nat) := min j 32 + (j-32)
def laneLimit (j : Nat) := (64 + (laneID j &&& 64)) % radix
def byteIndex (j mask : Nat) :=
  (selectLane ((laneID j &&& 63) ^^^ mask) (laneLimit j) (laneID j) <<< 2) % radix

theorem sameOffset (j : Nat) (hj : j < 64) :
    byteIndex j 32 = offset j 32 ∧ byteIndex j 16 = offset j 16 := by
  suffices ∀ l : Fin 64, byteIndex l 32 = offset l 32 ∧ byteIndex l 16 = offset l 16 from
    this ⟨j,hj⟩
  decide +kernel

theorem addresses (ix : Index c g f j) (links : Links c g) (hj : j < 64) :
    (∀ y, Arrive g 1500 y → f y 324 = offset j 32) ∧
    (∀ y, Arrive g 1504 y → f y 325 = offset j 16) := by
  have lane {b y} (m : (556,b,299) ∈ deps) (tr : Arrive g b y) : f y 299 = laneID j := by
    obtain ⟨u,atHi,e⟩ := prior ix links m tr
    obtain ⟨v,atLo,ev⟩ := prior ix links (a:=517) (r:=299) (by decide) atHi
    rw [e,ix.hi _ atHi,ev,ix.lo _ atLo]
    rfl
  have limit {b y} (m : (575,b,298) ∈ deps) (tr : Arrive g b y) : f y 298 = laneLimit j := by
    obtain ⟨u,atAdd,e⟩ := prior ix links m tr
    obtain ⟨v,atAnd,ev⟩ := prior ix links (a:=570) (r:=298) (by decide) atAdd
    rw [e,ix.limit _ atAdd,ev,ix.sub _ atAnd,lane (by decide) atAnd]
    rfl
  have masked {b y} (m : (574,b,296) ∈ deps) (tr : Arrive g b y) :
      f y 296 = laneID j &&& 63 := by
    obtain ⟨u,atAnd,e⟩ := prior ix links m tr
    rw [e,ix.row _ atAnd,lane (by decide) atAnd]
  constructor
  · intro y tr
    obtain ⟨s,sh,e⟩ := prior ix links (a:=592) (r:=324) (by decide) tr
    obtain ⟨t,sel,et⟩ := prior ix links (a:=589) (r:=294) (by decide) sh
    obtain ⟨u,inv,eu⟩ := prior ix links (a:=578) (r:=300) (by decide) sel
    rw [e,ix.sh0 _ sh,et,ix.sel0 _ sel,eu,ix.xor0 _ inv,masked (by decide) inv,
      limit (by decide) sel,lane (by decide) sel]
    exact (sameOffset j hj).1
  · intro y tr
    obtain ⟨s,sh,e⟩ := prior ix links (a:=598) (r:=325) (by decide) tr
    obtain ⟨t,sel,et⟩ := prior ix links (a:=594) (r:=296) (by decide) sh
    obtain ⟨u,inv,eu⟩ := prior ix links (a:=579) (r:=296) (by decide) sel
    rw [e,ix.sh1 _ sh,et,ix.sel1 _ sel,eu,ix.xor1 _ inv,masked (by decide) inv,
      limit (by decide) sel,lane (by decide) sel]
    exact (sameOffset j hj).2

#print axioms addresses

end Hcu.Attention.NormalPath
