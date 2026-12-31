import Hcu.Check.QBias

namespace Hcu.Attention.Iteration
open Raw CausalPath CausalSource CausalK

-- Product of the instruction graph and the four possible values
-- of the loop counter projection. Keep only counter-compatible edges.
def key (i t : Nat) := 4*i+t

def reverseEdges (g : Sync.Graph) (k : Kind) (x : Nat) (l : Labels) : Pred := Id.run do
  let mut p := Array.replicate (4*g.size) []
  for t in [:4] do
    for i in [:g.size] do
      if (label g l t i).isNone then continue
      let js := match g[i]! with
        | .halt => []
        | .edge j h => if j == h then [j] else [j,h]
        | .barrier j => [j]
      for j in js do
        if keep k x t i j then p := add p (key j (tick k t i)) (key i t)
  return p

def covers (g : Sync.Graph) (k : Kind) (x : Nat) (l : Labels) (p : Pred) :=
  (List.range 4).all fun t => (List.range g.size).all fun i =>
    (label g l t i).isNone || Exec.Targets (fun j =>
      !keep k x t i j || (pred p (key j (tick k t i))).contains (key i t)) g[i]!

def Valid (g : Sync.Graph) (k : Kind) (x : Nat) (p : Pred) :=
  ∀ w i t xs, Trace g k x w t i xs → t < 4 ∧
    ∀ n j, g[i]? = some n → Exec.Edges n j → keep k x t i j = true →
      key i t ∈ pred p (key j (tick k t i))

variable {g : Sync.Graph} {k : Kind} {p : Pred} {l : Labels} {x w i j t r : Nat}
    {c : Code} {xs : List Nat}

theorem valid {obs ev} (clock : validFor obs g k x l ev = true)
    (check : covers g k x l p = true) : Valid g k x p := by
  simp only [covers,List.all_eq_true,List.mem_range] at check
  intro w i t xs trace
  obtain ⟨ht,hi,_,u,lab,_⟩ := invariant clock trace
  refine ⟨ht,?_⟩
  intro n j atI edge allow
  have test := check t ht i hi
  rw [lab,getElem!_pos g i hi,(getElem?_eq_some_iff.mp atI).choose_spec] at test
  simp only [Option.isNone_some,Bool.false_or] at test
  have good : (!keep k x t i j || (pred p (key j (tick k t i))).contains (key i t)) = true := by
    cases n with
    | halt => contradiction
    | barrier h => change j = h at edge; subst j; exact test
    | edge a b =>
      change j = a ∨ j = b at edge
      rcases edge with rfl|rfl
      · exact ((Bool.and_eq_true _ _).mp test).1
      · exact ((Bool.and_eq_true _ _).mp test).2
  simpa only [allow,Bool.not_true,Bool.false_or,List.contains_iff_mem] using good

structure Point where
  pc : Nat
  turn : Nat
  deriving Repr, DecidableEq
def Point.id (z : Point) := key z.pc z.turn

-- A direct 16-byte load into LDS, with a scalar resource descriptor
-- and scalar offset. Prove preservation only for ordinary SGPRs.
def ldsRead (c : Code) (i : Nat) :=
  let arg := snd c i
  c[i]? == some (two 0xe05d1000 arg) && arg/256%256 == 0 &&
    arg/65536%256 < 26 && arg/2^24 < 104
def stable (c : Code) (i r : Nat) :=
  QBias.stable c i r || (r < 104 && ldsRead c i)

def link (c : Code) (p : Pred) (a b : Point) (reg : Nat) :=
  let seen := demand p (fixed b.id 0 0 a.id)
  a.turn < 4 && seen.contains b.id && !seen.contains 0 &&
    seen.toList.all fun u => (pred p u).all fun z =>
      z == a.id || (seen.contains z && stable c (z/4) reg)

def Reaches (c : Code) (g : Sync.Graph) (k : Kind) (x : Nat) (a b : Point) (reg : Nat) :=
  ∀ w xs, Trace g k x w b.turn b.pc xs →
    ∃ gap ys, xs = gap ++ a.pc::ys ∧ Trace g k x w a.turn a.pc ys ∧
      ∀ z ∈ gap, stable c z reg = true

theorem reaches {a b} (clock : Valid g k x p) (ck : link c p a b r = true) :
    Reaches c g k x a b r := by
  let seen := demand p (fixed b.id 0 0 a.id)
  change (a.turn < 4 && seen.contains b.id && !seen.contains 0 &&
    seen.toList.all fun u => (pred p u).all fun z =>
      z == a.id || (seen.contains z && stable c (z/4) r)) = true at ck
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,
    Std.HashSet.mem_toList,Std.HashSet.contains_iff_mem] at ck
  obtain ⟨⟨⟨limit,hb⟩,empty⟩,step⟩ := ck
  intro w xs tr
  suffices aux : ∀ t i xs, Trace g k x w t i xs → key i t ∈ seen →
      ∃ gap ys, xs = gap ++ a.pc::ys ∧ Trace g k x w a.turn a.pc ys ∧
        ∀ z ∈ gap, stable c z r = true from aux _ _ _ tr hb
  intro t i ys exec
  induction exec with
  | start =>
    intro start
    change 0 ∈ seen at start
    rw [Std.HashSet.contains_iff_mem.mpr start] at empty
    contradiction
  | @next i t j xs n prior node edge _ allow ih =>
    intro hj
    obtain ⟨ht,prev⟩ := clock _ _ _ _ prior
    have s := step _ hj _ (prev _ _ node edge allow)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Std.HashSet.contains_iff_mem] at s
    rcases s with eq|⟨mem,F⟩
    · change 4*i+t = 4*a.pc+a.turn at eq
      have u : i = a.pc := by omega
      have v : t = a.turn := by omega
      subst i t
      exact ⟨[],xs,rfl,prior,by simp⟩
    obtain ⟨gap,y,eq,tr,all⟩ := ih mem
    rw [show key i t / 4 = i by unfold key; omega] at F
    exact ⟨i::gap,y,by rw [eq]; rfl,tr,by simpa using And.intro F all⟩

theorem propagate {α : Type} {a : Point} (path : Trace g k x w t i xs)
    (edge : Reaches c g k x a ⟨i,t⟩ r) (obs : List Nat → α)
    (frame : ∀ i y, WidePack.Arrive g i y → stable c i r = true → obs (i::y) = obs y) :
    ∃ y gap, Trace g k x w a.turn a.pc y ∧ xs = gap ++ a.pc::y ∧ obs xs = obs (a.pc::y) := by
  obtain ⟨gap,y,eq,tr,all⟩ := edge w xs path
  refine ⟨y,gap,tr,eq,?_⟩
  subst xs
  have walk := arrive (base path)
  clear edge path
  induction gap generalizing i with
  | nil => rfl
  | cons j rest ih =>
    have here : WidePack.Arrive g j (rest ++ a.pc::y) := CausalSource.earlier walk (a:=[]) rfl
    rw [List.cons_append,frame j _ here (all j (by simp))]
    exact ih (fun k mem => all k (by simp [mem])) here

#print axioms reaches
#print axioms propagate
end Hcu.Attention.Iteration
