import Hcu.Check.KVHead
import Hcu.Check.CausalChoice
import Hcu.Sem.Rendezvous

namespace Hcu.Attention.CausalK
open Raw CausalPath

-- Fixed D128 causal launch. Counter slices use the same raw
-- instructions as the nonempty branch proof. s0 is reloaded from
-- window slot 7 at the lower-bound cut in KV.
def limits (c : Code) (k : Kind) (x : Nat) : Option (Nat × Nat) := do
  let read := fun f r => CausalGrid.get f r 0
  match k with
  | .out =>
    let f ← CausalChoice.slice c [(56,2-x),(33,129),(69,129),(7,0)]
      [190,194,195,196,197,198,199,200,201,202,203,204,206,208,209]
    return (← read f 65,0)
  | .dq =>
    let f ← CausalChoice.slice c [(6,x),(81,129),(54,0),(3,129)] CausalChoice.q0
    let g ← CausalChoice.slice c [(57,129),(6,x),(95,129),(54,0),(53,129)] CausalChoice.q1
    return (← read f 84,← read g 62)
  | .kv =>
    let f ← CausalChoice.slice c [(6,x),(65,129)] [165,174,177,178,179,180]
    let a ← CausalChoice.slice c [(56,← read f 56),(65,129),(66,129),(0,0)]
      [515,516,520,522,527,532,534,539]
    let g ← CausalChoice.slice c [(67,x),(78,129),(72,129)]
      (CausalChoice.kv1 ++ [2147,2149,2150,2151,2152])
    let b ← CausalChoice.slice c [(46,← read g 46),(72,129),(59,129),(0,0)]
      [2455,2465,2470,2472,2476,2478,2480,2482]
    guard ((← read f 9) == 3 && (← read g 47) == 3)
    return ((← read f 9)-(← read a 6),(← read g 47)-(← read b 67))

def trips (k : Kind) (x : Nat) : Nat × Nat :=
  match k with
  | .out => (3-x,0)
  | .dq => (2,3)
  | .kv => (3-x,1+x)

def ops : Kind → List (Nat × Nat)
  | .out => [(376,0xbec700c1),(732,0xbf078141),(733,0x858280c1),(757,0x86827e02),
    (758,0xbf840217),(1111,0x8147c341),(1112,0xbf048047),(1114,0xbf840010),(1128,0xbf048047),
    (1130,0xbf8501c8),(1144,0x819a4780),(1152,0xbf820003),(1153,0x811a811a),
    (1154,0xbf07811a),(1155,0xbf8401ad),(1412,0xbf06801a),(1413,0xbf85fe61)]
  | .dq => [(1321,0xbf068154),(1322,0xbe8c01c1),(1323,0xbf8500a0),(1419,0xbe8c0180),
    (1420,0x868c7e0c),(1421,0xbf8400af),(1537,0x8154c154),(1540,0xbf078054),
    (1541,0xbf840023),(3211,0xbf06813e),(3212,0xbe8401c1),(3213,0xbf8500a0),
    (3309,0xbe840180),(3310,0x86847e04),(3311,0xbf8400af),(3427,0x813ec13e),
    (3430,0xbf07803e),(3431,0xbf840023)]
  | .kv => [(1076,0x8682367e),(1077,0xbf85039c),(1082,0x8109c109),(1340,0xbf050609),
    (1352,0x85b680c1),(2977,0x86823a7e),(2979,0xbf85039c),(2984,0x812fc12f),
    (3173,0xbf05432f),(3175,0x85ba80c1),(1361,0x86ea367e),(1379,0xbf870012),
    (3273,0x86ea3a7e),(3281,0xbf870012)] ++ KVHead.ops

-- t counts executed counter updates. dQ decrements at the latch,
-- KV immediately after the header, O increments before the exit test.
def tick (k : Kind) (t i : Nat) :=
  match k with
  | .out => if i == 1153 then t+1 else t
  | .dq => if i == 1971 then 0 else if i == 1537 || i == 3427 then t+1 else t
  | .kv => if i == 2026 then 0 else if i == 1082 || i == 2984 then t+1 else t

def branch (k : Kind) (x t i : Nat) : Option Bool :=
  let (a,b) := trips k x
  match k,i with
  | .out,758 => some (a == 1)
  | .out,1114 => some (3 ≤ a)
  | .out,1130 => some true
  | .out,1155 => some (3-a+t == 1)
  | .out,1413 => some (3-a+t == 0)
  | .dq,1323 => some (a == t+1)
  | .dq,1421 => some (a != t+1)
  | .dq,1541 => some (a == t)
  | .dq,3213 => some (b == t+1)
  | .dq,3311 => some (b != t+1)
  | .dq,3431 => some (b == t)
  | .kv,1077 | .kv,1379 => some (a ≤ t)
  | .kv,2979 | .kv,3281 => some (b ≤ t)
  | .kv,_ => KVHead.branch i
  | _,_ => none

def keep (k : Kind) (x t i j : Nat) :=
  nonempty k i j && match branch k x t i with
    | none => true
    | some taken => (j != i+1) == taken

def event (c : Code) (i : Nat) := matrix (fst c i) || fst c i == 0xbf8a0000
def block (c : Code) (lo hi : Nat) := (List.range' lo (hi-lo)).filter (event c)
def dqBlock (c : Code) (off n : Nat) :=
  (List.range n).flatMap fun j =>
    block c (790+off) (1323+off) ++
    if j+1 == n then block c (1422+off) (1537+off) else block c (1324+off) (1420+off)

def expected (c : Code) (k : Kind) (x : Nat) : List Nat :=
  let (a,b) := trips k x
  match k with
  | .out => block c 0 758 ++ (if 2 ≤ a then block c 759 1115 else []) ++
      (if 3 ≤ a then block c 1156 1413 else [])
  | .dq => dqBlock c 0 a ++ dqBlock c 1890 b
  | .kv => (List.replicate a (block c 1078 1704)).flatten ++
      (List.replicate b (block c 2980 3606)).flatten

-- The worklist proposes a prefix length for (pc,t). The proof uses
-- only the local checks below, not completeness of the worklist.
abbrev Labels := Array (Option Nat)
def label (g : Sync.Graph) (l : Labels) (t i : Nat) := (l[t*g.size+i]?).join
def proposeFor (observe : Nat → Bool) (g : Sync.Graph) (k : Kind) (x : Nat) : Labels := Id.run do
  let mut l := Array.replicate (4*g.size) none
  let mut todo : List (Nat × Nat × Nat) := [(0,0,0)]
  for _ in [:(8*g.size+1)] do
    let (i,t,r)::rest := todo | break
    todo := rest
    if i ≥ g.size || t ≥ 4 || (label g l t i).isSome then continue
    l := l.set! (t*g.size+i) (some r)
    let next := tick k t i
    let len := r+(observe i).toNat
    let dst := match g[i]! with
      | .halt => []
      | .barrier j => [j]
      | .edge j h => if j == h then [j] else [j,h]
    for j in dst do
      if keep k x t i j then todo := (j,next,len)::todo
  return l


-- Move compiler trampolines between the branch source and its
-- continuation. For the loop bodies, rotate around the counter update.
-- The score is independently checked on every reachable edge.
-- Move the interval [lo,hi] immediately after an earlier instruction.
def earlier (i after lo hi : Nat) :=
  if lo ≤ i && i ≤ hi then after+1+(i-lo)
  else if after < i && i < lo then i+(hi+1-lo) else i

-- Move [lo,hi] immediately after a later instruction.
def later (i lo hi after : Nat) :=
  if lo ≤ i && i ≤ hi then after-(hi-i)
  else if hi < i && i ≤ after then i-(hi+1-lo) else i

def rank (k : Kind) (t i : Nat) : Nat :=
  let phase := if (k == .dq && i > 1971) || (k == .kv && i > 2026) then 4 else 0
  let pc := match k with
    | .out => earlier (later (earlier i 180 1116 1126) 1153 1153 1426) 1589 1600 1607
    | .dq => earlier (earlier i 789 1538 1576) 2679 3428 3466
    | .kv => later (later i 1074 1082 1717) 2976 2984 3619
  (phase+t)*4000 + pc

def edgeOK (g : Sync.Graph) (l : Labels) (k : Kind) (x t i r j : Nat) :=
  !keep k x t i j || (tick k t i < 4 && j < g.size &&
    decide (label g l (tick k t i) j = some r) &&
    decide (rank k t i < rank k (tick k t i) j ∧ rank k (tick k t i) j < 32000))

def ruleFor (observe : Nat → Bool) (g : Sync.Graph) (k : Kind) (x : Nat) (l : Labels)
    (ev : Array Nat) (t i : Nat) :=
  match label g l t i with
  | none => true
  | some r =>
    let hit := observe i
    match g[i]! with
    | .halt => !hit && r == ev.size
    | n => (!hit || decide (ev[r]? = some i)) &&
      Exec.Targets (edgeOK g l k x t i (r+hit.toNat)) n

def validFor (observe : Nat → Bool) (g : Sync.Graph) (k : Kind) (x : Nat) (l : Labels) (ev : Array Nat) :=
  decide (0 < g.size ∧ label g l 0 0 = some 0) &&
    (List.range 4).all fun t => (List.range g.size).all (ruleFor observe g k x l ev t)

-- Reverse history follows WidePack.Arrive. Latch and header tests
-- are applied only on the branch edges that a wave reaches.
inductive Trace (g : Sync.Graph) (k : Kind) (x w : Nat) : Nat → Nat → List Nat → Prop
  | start : Trace g k x w 0 0 []
  | next {i t j xs n} (p : Trace g k x w t i xs) (node : g[i]? = some n)
      (e : Exec.Edges n j) (ok : permitted k x w i j = true) (counter : keep k x t i j = true) :
      Trace g k x w (tick k t i) j (i::xs)

theorem base {g k x w t i xs} (p : Trace g k x w t i xs) : Walk g k x w i xs := by
  induction p with
  | start => exact .start
  | next _ node e ok _ ih => exact .next ih node e ok

theorem localRule {observe g k x l ev t i r n} (v : validFor observe g k x l ev = true)
    (ht : t < 4) (hi : i < g.size) (lab : label g l t i = some r)
    (node : g[i]? = some n) :
    (match n with
    | .halt => !(observe i) && r == ev.size
    | n => (!(observe i) || decide (ev[r]? = some i)) &&
      Exec.Targets (edgeOK g l k x t i (r+(observe i).toNat)) n) = true := by
  simp only [validFor,Bool.and_eq_true,List.all_eq_true,List.mem_range] at v
  have h := v.2 t ht i hi
  obtain ⟨_,eq⟩ := getElem?_eq_some_iff.mp node
  unfold ruleFor at h
  rw [lab,getElem!_pos g i hi,eq] at h
  cases n <;> exact h

theorem invariant {observe g k x l ev w t i xs} (v : validFor observe g k x l ev = true)
    (p : Trace g k x w t i xs) :
    t < 4 ∧ i < g.size ∧ (xs.length ≤ rank k t i ∧ rank k t i < 32000) ∧ ∃ r, label g l t i = some r ∧
      xs.reverse.filter observe = ev.toList.take r := by
  induction p with
  | start =>
    have a := of_decide_eq_true ((Bool.and_eq_true _ _).mp v).1
    exact ⟨by decide,a.1,by cases k <;> decide,0,a.2,by simp⟩
  | @next i t j xs n prior node e ok count ih =>
    obtain ⟨ht,hi,inv,r,lab,pre⟩ := ih
    have rule' := localRule v ht hi lab node
    have step : (!(observe i) || decide (ev[r]? = some i)) = true ∧
        edgeOK g l k x t i (r+(observe i).toNat) j = true := by
      cases n with
      | halt => contradiction
      | barrier h => change j = h at e; subst j; exact (Bool.and_eq_true _ _).mp rule'
      | edge a b =>
        change j = a ∨ j = b at e
        obtain ⟨hit,rest⟩ := (Bool.and_eq_true _ _).mp rule'
        rcases e with rfl|rfl
        · exact ⟨hit,((Bool.and_eq_true _ _).mp rest).1⟩
        · exact ⟨hit,((Bool.and_eq_true _ _).mp rest).2⟩
    have dst := step.2
    simp only [edgeOK,count,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at dst
    refine ⟨dst.1.1.1,dst.1.1.2,⟨by rw [List.length_cons]; omega,dst.2.2⟩,r+(observe i).toNat,dst.1.2,?_⟩
    rw [List.reverse_cons,List.filter_append,pre]
    cases eq : observe i with
    | false => simp [eq]
    | true =>
      have hit := step.1
      simp only [eq,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hit
      simp only [Bool.toNat_true,List.take_add_one,Array.getElem?_toList,hit]
      simp [eq]

theorem ordered {observe g k x l ev w t i xs} (v : validFor observe g k x l ev = true)
    (p : Trace g k x w t i xs) (halt : g[i]? = some .halt) :
    xs.reverse.filter observe = ev.toList := by
  obtain ⟨ht,hi,inv,r,lab,pre⟩ := invariant v p
  have done := localRule v ht hi lab halt
  have eq : r = ev.toList.length := by
    simp only [Array.length_toList]
    exact eq_of_beq ((Bool.and_eq_true _ _).mp done).2
  rw [pre,eq,List.take_length]

-- MMAC and barrier projection. Other projections use the same
-- trace induction and the same branch rules with a different filter.
abbrev propose (c : Code) := proposeFor (event c)
abbrev valid (c : Code) := validFor (event c)

def admits (k : Kind) (x w t i j : Nat) :=
  keep k x t i j && permitted k x w i j

def enabled (k : Kind) (x w t i : Nat) : Sync.Node → Bool
  | .halt => true
  | .barrier j => admits k x w t i j
  | .edge j h => admits k x w t i j || admits k x w t i h

def progress (g : Sync.Graph) (k : Kind) (x : Nat) (l : Labels) :=
  (List.range 4).all fun t => (List.range g.size).all fun i =>
    (label g l t i).isNone || (List.range 4).all fun w => enabled k x w t i g[i]!

theorem advance {c g k x l ev w t i xs} (v : valid c g k x l ev = true)
    (ok : progress g k x l = true) (hw : w < 4) (p : Trace g k x w t i xs) :
    g[i]? = some .halt ∨ ∃ j, Trace g k x w (tick k t i) j (i::xs) := by
  obtain ⟨ht,hi,_,r,lab,_⟩ := invariant v p
  simp only [progress,List.all_eq_true,List.mem_range] at ok
  have go := ok t ht i hi
  rw [lab,getElem!_pos g i hi] at go
  have ready : enabled k x w t i g[i] = true := by
    have all : ∀ z, z < 4 → enabled k x z t i g[i] = true := by simpa using go
    exact all w hw
  have node : g[i]? = some g[i] := getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  have step : ∀ j, Exec.Edges g[i] j → admits k x w t i j = true →
      Trace g k x w (tick k t i) j (i::xs) := fun j e a =>
    .next p node e ((Bool.and_eq_true _ _).mp a).2 ((Bool.and_eq_true _ _).mp a).1
  cases h : g[i] with
  | halt => exact .inl (by rw [node,h])
  | barrier j =>
    rw [h] at ready
    exact .inr ⟨j,step j (by rw [h]; rfl) ready⟩
  | edge j u =>
    rw [h] at ready
    rcases (Bool.or_eq_true _ _).mp ready with a|a
    · exact .inr ⟨j,step j (by rw [h]; exact .inl rfl) a⟩
    · exact .inr ⟨u,step u (by rw [h]; exact .inr rfl) a⟩

theorem completion {c g k x l ev w t i xs} (v : valid c g k x l ev = true)
    (ok : progress g k x l = true) (hw : w < 4) (p : Trace g k x w t i xs) :
    ∃ u j ys, Trace g k x w u j (ys++xs) ∧ g[j]? = some .halt := by
  suffices aux : ∀ n t i xs, xs.length+n = 32000 → Trace g k x w t i xs →
      ∃ u j ys, Trace g k x w u j (ys++xs) ∧ g[j]? = some .halt by
    obtain ⟨_,_,⟨le,lt⟩,_⟩ := invariant v p
    exact aux (32000-xs.length) _ _ _ (by omega) p
  intro n
  induction n with
  | zero =>
    intro t i xs eq tr
    obtain ⟨_,_,⟨le,lt⟩,_⟩ := invariant v tr
    omega
  | succ n ih =>
    intro t i xs eq tr
    rcases advance v ok hw tr with halt|⟨j,next⟩
    · exact ⟨t,i,[],tr,halt⟩
    obtain ⟨u,h,ys,run,done⟩ := ih _ _ _ (by simp; omega) next
    exact ⟨u,h,ys++[i],by simpa using run,done⟩

def totals (k : Kind) (x : Nat) : Nat × Nat :=
  match k with
  | .out => (64*(3-x),1+13*(3-x))
  | .dq => (960,118)
  | .kv => (512,128)

def counts (c : Code) (ev : List Nat) :=
  ((ev.filter fun i => matrix (fst c i)).length,
   (ev.filter fun i => fst c i == 0xbf8a0000).length)

def check (c : Code) (g : Sync.Graph) (k : Kind) (x : Nat) :=
  let l := propose c g k x
  let ev := expected c k x
  decide (limits c k x = some (trips k x)) &&
  decide (counts c ev = totals k x) &&
  valid c g k x l ev.toArray && progress g k x l

def encodings (c : Code) (k : Kind) :=
  (ops k).all fun d => c[d.1]? == some d.2

def accepts (c : Code) (k : Kind) :=
  encodings c k && (Sync.graph c).any fun g =>
    (List.range (bound k)).all (check c g k)

def Contract (c : Code) (g : Sync.Graph) (k : Kind) (x : Nat) :=
  limits c k x = some (trips k x) ∧ counts c (expected c k x) = totals k x ∧
  ∀ w t i xs, w < 4 → Trace g k x w t i xs →
    xs.length < 32000 ∧ CausalChoice.Run c g k x w i xs ∧
    (∃ u j ys, Trace g k x w u j (ys++xs) ∧ g[j]? = some .halt) ∧
    (g[i]? = some .halt → xs.reverse.filter (event c) = expected c k x ∧
      counts c (xs.reverse.filter (event c)) = totals k x)

def Certified (c : Code) (k : Kind) (bs : List WidePack.Group) :=
  encodings c k = true ∧ ∃ g, Sync.graph c = some g ∧
    ∀ x, x < bound k → Contract c g k x ∧
    ∀ w t i xs, w < 4 → Trace g k x w t i xs → g[i]? = some .halt →
      WidePack.Arrive g i xs ∧
      ∀ a, a < groups k → ∃ b, bs[a]? = some b ∧
        (∀ j ∈ xs, clean c j = true) ∧
        ∀ (slot : Nat) (r : Pack.Route), b.routes[slot]? = some r →
          xs.count r.store = (CausalChoice.maskOpen k a x w).toNat

theorem certify {c k bs} (ok : accepts c k = true) (p : CausalChoice.Certified c k bs) :
    Certified c k bs := by
  obtain ⟨agree,_,g,graph,_,_,stores⟩ := p
  simp only [accepts,check,Bool.and_eq_true,graph,Option.any_some,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at ok
  refine ⟨ok.1,g,graph,?_⟩
  intro x hx
  obtain ⟨⟨⟨lim,num⟩,v⟩,go⟩ := ok.2 x hx
  constructor
  · refine ⟨lim,num,?_⟩
    intro w t i xs hw path
    have lt := (invariant v path).2.2.1
    refine ⟨by omega,(CausalChoice.walk agree hx g w i xs).mpr (base path),
      completion v go hw path,?_⟩
    intro halt
    have eq := ordered v path halt
    rw [List.toList_toArray] at eq
    exact ⟨eq,by rw [eq]; exact num⟩
  intro w t i xs _ path halt
  exact stores _ _ _ _ hx ((CausalChoice.walk agree hx g w i xs).mpr (base path)) halt

-- The same PC sequence, not just equal barrier counts.
theorem same {c g k x w t i xs w' t' i' ys} (h : Contract c g k x)
    (hw : w < 4) (hw' : w' < 4)
    (p : Trace g k x w t i xs) (q : Trace g k x w' t' i' ys)
    (a : g[i]? = some .halt) (b : g[i']? = some .halt) :
    xs.reverse.filter (event c) = ys.reverse.filter (event c) :=
  ((h.2.2 _ _ _ _ hw p).2.2.2 a).1.trans ((h.2.2 _ _ _ _ hw' q).2.2.2 b).1.symm

-- A mismatching counter update or prefix index, an omitted dynamic
-- event, or a self-loop skipping progress must fail independently.
def rejects (c : Code) (k : Kind) :=
  (ops k).all (fun d => !encodings (c.set! d.1 0xbf800000) k) &&
  (Sync.graph c).any fun g => (List.range (bound k)).all fun x =>
    let l := propose c g k x
    let ev := (expected c k x).toArray
    !valid c g k x (l.set! 1 (some 9)) ev &&
    !valid c g k x l ev.pop &&
    !valid c (g.set! 0 (.edge 0 1)) k x l ev

#print axioms certify
#print axioms same
#print axioms completion

-- Project every instruction, including non-MMAC arithmetic, to the
-- existing work-group scheduler. A wait counts as local work here.
-- Memory completion and the microarchitecture of waits remain separate.
def encode (c : Code) (pcs : List Nat) : Rendezvous.Trace :=
  pcs.map fun i => (i,fst c i != 0xbf8a0000)

theorem extract (c : Code) (pcs : List Nat) :
    Rendezvous.barriers (encode c pcs) =
      (pcs.filter (event c)).filter (fun i => fst c i == 0xbf8a0000) := by
  induction pcs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : fst c i = 0xbf8a0000
    · simp [encode,Rendezvous.barriers,event,h] at ih ⊢
      exact ih
    · have neq : (fst c i != 0xbf8a0000) = true := bne_iff_ne.mpr h
      cases hm : matrix (fst c i) <;>
        simp [encode,Rendezvous.barriers,event,h,hm,neq] at ih ⊢ <;> exact ih

def batch (c : Code) (hist : Fin 4 → List Nat) : Rendezvous.Group :=
  (List.finRange 4).map fun w => encode c (hist w).reverse

def Complete (g : Sync.Graph) (k : Kind) (x : Nat) (hist : Fin 4 → List Nat) :=
  ∀ w : Fin 4, ∃ t i, Trace g k x w t i (hist w) ∧ g[i]? = some .halt

theorem safe {c g k x hist} (h : Contract c g k x) (p : Complete g k x hist) :
    Rendezvous.Safe (batch c hist) := by
  apply Rendezvous.safe
  refine ⟨(expected c k x).filter (fun i => fst c i == 0xbf8a0000),?_⟩
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,i,tr,halt⟩ := p w
  rw [extract,((h.2.2 _ _ _ _ w.isLt tr).2.2.2 halt).1]

theorem extend {c g k x} (h : Contract c g k x)
    (prefixes : Fin 4 → List Nat)
    (p : ∀ w : Fin 4, ∃ t i, Trace g k x w t i (prefixes w)) :
    ∃ hist, Complete g k x hist ∧ (∀ w, ∃ ys, hist w = ys ++ prefixes w) ∧
      Rendezvous.Safe (batch c hist) := by
  have one : ∀ w : Fin 4, ∃ ys t i, Trace g k x w t i (ys ++ prefixes w) ∧
      g[i]? = some .halt := by
    intro w
    obtain ⟨t,i,tr⟩ := p w
    obtain ⟨u,j,ys,path,halt⟩ := (h.2.2 _ _ _ _ w.isLt tr).2.2.1
    exact ⟨ys,u,j,path,halt⟩
  let hist := fun w => Classical.choose (one w) ++ prefixes w
  have he : Complete g k x hist := fun w => Classical.choose_spec (one w)
  exact ⟨hist,he,fun w => ⟨_,rfl⟩,safe h he⟩

def GroupSafe (c : Code) (k : Kind) :=
  ∃ g, Sync.graph c = some g ∧ ∀ x, x < bound k →
    (∃ hist, Complete g k x hist) ∧
    ∀ hist, Complete g k x hist → Rendezvous.Safe (batch c hist)

theorem joint {c k bs} (checked : Certified c k bs) : GroupSafe c k := by
  obtain ⟨_,g,graph,all⟩ := checked
  refine ⟨g,graph,?_⟩
  intro x hx
  have h := (all x hx).1
  obtain ⟨hist,p,_⟩ := extend h (fun _ => []) (fun w => ⟨0,0,.start⟩)
  exact ⟨⟨hist,p⟩,fun _ => safe h⟩

#print axioms joint

-- The test at 1077/2979 consumes the mask saved in the previous
-- iteration. On its first entry the kernel jumps over the test.
-- Values here denote the live counter at the corresponding cut.
def tests : Kind → List Nat
  | .out => [758,1114,1130,1155,1413]
  | .dq => [1323,1421,1541,3213,3311,3431]
  | .kv => [1077,1379,2979,3281]

def useExec : Kind → List Nat
  | .out => [757]
  | .dq => [1420,3310]
  | .kv => [1076,1361,2977,3273,794,2702]

def fullAnd (bit : Bool) :=
  let v : BitVec 64 := if bit then -1 else 0
  (v &&& (-1)) != 0

def bits (k : Kind) (x t i : Nat) : Option Bool :=
  let (a,b) := trips k x
  let u := BitVec.ofNat 32 a
  let v := BitVec.ofNat 32 b
  let n := BitVec.ofNat 32 t
  let head := 0 - (u - 3) + n
  match k,i with
  | .out,758 => some (!(fullAnd (u != 1)))
  | .out,1114 => some (!((u-3).slt 0))
  | .out,1130 => some ((-1 : BitVec 32).slt 0)
  | .out,1155 => some (!(head != 1))
  | .out,1413 => some (head == 0)
  | .dq,1323 => some (u-n == 1)
  | .dq,1421 => some (!(fullAnd (u-n == 1)))
  | .dq,1541 => some (!(u-n != 0))
  | .dq,3213 => some (v-n == 1)
  | .dq,3311 => some (!(fullAnd (v-n == 1)))
  | .dq,3431 => some (!(v-n != 0))
  | .kv,1077 | .kv,1379 => some (fullAnd (((3 : BitVec 32)-n).sle (3-u)))
  | .kv,2979 | .kv,3281 => some (fullAnd (((3 : BitVec 32)-n).sle (3-v)))
  | _,_ => none

def agreeAt (k : Kind) (x t i : Nat) :=
  -- PC 1130 is on the skipped-second-tile path (s71 = -1).
  decide (bits k x t i = branch k x t i)

theorem counters (k : Kind) (x t : Nat) (hx : x < bound k) (ht : t < 4) :
    ∀ i ∈ tests k, agreeAt k x t i = true := by
  have all : ∀ k : Fin 3, ∀ x t : Fin 4,
      let y := if k.val == 0 then Kind.out else if k.val == 1 then Kind.dq else Kind.kv
      x.val < bound y → (tests y).all (agreeAt y x.val t.val) = true := by decide +kernel
  have lim : x < 4 := by cases k <;> simp [CausalPath.bound] at hx <;> omega
  have pr : (tests k).all (agreeAt k x t) = true := by
    cases k
    · exact all 0 ⟨x,lim⟩ ⟨t,ht⟩ hx
    · exact all 1 ⟨x,lim⟩ ⟨t,ht⟩ hx
    · exact all 2 ⟨x,lim⟩ ⟨t,ht⟩ hx
  exact List.all_eq_true.mp pr

def masks (k : Kind) (l : Reconverge.Labels) :=
  (useExec k).all fun i => decide (Reconverge.label l i = .full)

def Control (c : Code) (k : Kind) :=
  (∃ g, Sync.graph c = some g ∧
    ∀ pc ∈ useExec k, ∀ s, Reconverge.Reaches c g pc s → s.active = -1) ∧
  ∀ x t, x < bound k → t < 4 → ∀ i ∈ tests k, agreeAt k x t i = true

theorem control {c k l} (m : masks k l = true) (re : Reconverge.accepts c l = true)
    (ok : accepts c k = true) : Control c k := by
  cases gdef : Sync.graph c with
  | none => simp [accepts,gdef] at ok
  | some g =>
    refine ⟨⟨g,gdef,?_⟩,counters k⟩
    intro pc mem s reach
    simp only [Reconverge.accepts,gdef] at re
    have h := Reconverge.invariant re reach
    simp only [masks,List.all_eq_true,decide_eq_true_eq] at m
    rw [m pc mem] at h
    exact h

#print axioms control



-- Select the store for a particular halfword, not just a static group.
-- The predicate at the end ranges over arbitrary completed waves.
def Once (g : Sync.Graph) (k : Kind) (x tid pc : Nat) :=
  ∀ t i xs, Trace g k x (tid/64) t i xs → g[i]? = some .halt → xs.count pc = 1

def Forward (c : Code) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base h i j, base + 66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let z := 2-i/64
      let tid := Placement.owner (i%64) j
      CausalTail.address base h z tid (j/8) (j%2) = CausalTail.target base h i j ∧
      ∃ r, Pack.Payload c r ∧
        c[r.store]? = some (two (0xdc708000+16*(j/8)) (0x7f0001+256*r.data)) ∧
        Once g .out z tid r.store

theorem forward {c bs} (p : CausalPath.Certified c .out bs) (o : CausalTail.Certified c bs) :
    Forward c := by
  obtain ⟨_,g,b,a,eq,rfl,_,_,_,_,one⟩ := o
  refine ⟨g,eq,?_⟩
  intro ptr h i j mem hh hi hj z tid
  obtain ⟨ac,addr,_,_,_,r,rp,pay,word,_⟩ := one ptr h i j mem hh hi hj
  refine ⟨addr,r,pay,word,?_⟩
  intro t u xs tr done
  exact CausalPath.output p ac (b:=b) rfl rp eq (base tr) done

open CausalGrid (Ordered Hits SameThread)

def Backward (c : Code) (q : Bool) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base v h i j, base + 66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let r := CausalGrid.last q v h i j
      Hits q v base h i j r ∧
      (∀ stamp, Ordered q v stamp → ∀ w, Hits q v base h i j w →
        SameThread w r ∧ (w = r ∨ stamp w < stamp r)) ∧
      ∃ p, Pack.Payload c p ∧
        c[p.store]? = some (two (0xdc708000+16*r.k)
          (0x7f0000+256*p.data+CausalGrad.dst (CausalGrid.visit q r))) ∧
        Once g (grad q) r.x r.tid p.store

theorem backward {c bs q} (p : CausalPath.Certified c (grad q) bs)
    (o : CausalGrid.Certified c q bs) : Backward c q := by
  obtain ⟨⟨g,eq,_⟩,_,binding,_,_⟩ := o
  refine ⟨g,eq,?_⟩
  intro ptr v h i j mem hh hi hj r
  have hit : Hits q v ptr h i j r :=
    (CausalGrid.latest q v _ (CausalGrid.passClock q v) hh hi hj).1
  obtain ⟨_,_,b,u,a,row,hb,hu,_,_,word,pay,_⟩ := binding v r ptr hit.1 mem
  refine ⟨hit,fun stamp ord => (CausalGrid.latest (base:=ptr) q v stamp ord hh hi hj).2,
    u,pay,word,?_⟩
  intro t m xs tr done
  exact CausalPath.gradient p hit.1 ⟨b,u,hb,hu,rfl⟩ eq (base tr) done

#print axioms forward
#print axioms backward

end Hcu.Attention.CausalK
