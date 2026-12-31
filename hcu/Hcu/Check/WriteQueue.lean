import Hcu.Check.GridWrite

namespace Hcu.Contiguous.WriteQueue
open Entry (output)
open Dispatch (addr writer atCell)

-- One ticket per dynamic (block, work item, store ordinal) in the
-- decoded epilogue. No matrix addresses occur in the transition rules.
abbrev Job (m : Nat) := Fin (16*m) × Fin 512 × Fin 128
abbrev Pair (α : Type) := α × α
abbrev Mem (α : Type) := Nat → α
abbrev Source (m : Nat) (α : Type) := Job m → Pair α → Prop

structure Launch (m : Nat) where
  code : Attention.Raw.Code
  graph : Attention.Sync.Graph
  ext : Bool
  rows : Nat → Nat

variable {m : Nat} {α : Type}

def Launch.issue (l : Launch m) (j : Job m) (p : Nat) :=
  GridWrite.Run l.code l.graph l.ext m l.rows j.1 j.2.1 j.2.2 p

def Launch.checked (l : Launch m) :=
  GridWrite.Total l.code l.graph l.ext m l.rows

inductive Phase (α : Type)
  | fresh
  | pending (p : Nat) (v : Pair α)
  | done

structure State (m : Nat) (α : Type) where
  mem : Mem α
  stage : Job m → Phase α

def peek (a : Mem α) (p : Nat) : Pair α := (a p,a (p+1))
def put (a : Mem α) (p : Nat) (v : Pair α) : Mem α := fun i =>
  if i = p then v.1 else if i = p+1 then v.2 else a i

def init (m : Nat) (a : Mem α) : State m α := ⟨a,fun _ => .fresh⟩

def start (s : State m α) (j : Job m) (p : Nat) (v : Pair α) : State m α :=
  ⟨s.mem,fun u => if u = j then .pending p v else s.stage u⟩

def commit (s : State m α) (j : Job m) (p : Nat) (v : Pair α) : State m α :=
  ⟨put s.mem p v,fun u => if u = j then .done else s.stage u⟩

-- Allow any order, even across waves and blocks. An issue puts a
-- packet in flight, and retirement reads both bytes from that packet.
inductive Step (l : Launch m) (supply : Source m α) : State m α → State m α → Prop
  | send {s j p v} (openSlot : s.stage j = .fresh)
      (effect : l.issue j p) (data : supply j v) : Step l supply s (start s j p v)
  | retire {s j p v} (pending : s.stage j = .pending p v) :
      Step l supply s (commit s j p v)

inductive Run (l : Launch m) (supply : Source m α) (a : Mem α) : Nat → State m α → Prop
  | begin : Run l supply a 0 (init m a)
  | next {n s t} : Run l supply a n s → Step l supply s t → Run l supply a (n+1) t

def Outside (m i : Nat) := i < output ∨ output + 2*(256*m*4096) ≤ i
def Finished (s : State m α) := ∀ j, s.stage j = .done

def Valid (l : Launch m) (supply : Source m α) (a : Mem α) (s : State m α) :=
  (∀ i, Outside m i → s.mem i = a i) ∧
  ∀ j p, l.issue j p →
    match s.stage j with
    | .fresh => peek s.mem p = peek a p
    | .pending q v => p = q ∧ supply j v ∧ peek s.mem p = peek a p
    | .done => supply j (peek s.mem p)

variable {l : Launch m} {supply : Source m α} {a : Mem α} {s t : State m α}
  {j u : Job m} {p q n : Nat}

theorem existsAddr (ok : l.checked) (j : Job m) :
    l.issue j (addr output 4096 m j.1 j.2.1 j.2.2) :=
  ok.1 _ _ _ j.1.isLt j.2.1.isLt j.2.2.isLt

theorem unique (x : l.issue j p) (y : l.issue j q) : p = q :=
  congrArg (fun z => z.2.2) (Option.some.inj (x.2.2.2.symm.trans y.2.2.2))

theorem disjoint (ok : l.checked) (x : l.issue j p) (y : l.issue u q) (ne : j ≠ u) :
    p+2 ≤ q ∨ q+2 ≤ p := by
  by_cases h : p+2 ≤ q
  · exact .inl h
  by_cases b : q+2 ≤ p
  · exact .inr b
  obtain ⟨eq,t,r⟩ := ok.2.2.2 _ _ _ _ _ _ _ _ x y (by omega) (by omega)
  exact False.elim (ne (Prod.ext (Fin.ext eq) (Prod.ext (Fin.ext t) (Fin.ext r))))

theorem effect (ok : l.checked) (v : Valid l supply a s)
    {z : Pair α} (h : s.stage j = .pending p z) :
    l.issue j p ∧ output ≤ p ∧ p+2 ≤ output+2*(256*m*4096) ∧ supply j z := by
  have x := existsAddr ok j
  have eval := v.2 j _ x
  rw [h] at eval
  obtain ⟨rfl,data,_⟩ := eval
  exact ⟨x,(ok.2.1 _ _ _ _ x).1,(ok.2.1 _ _ _ _ x).2,data⟩

theorem untouched (v : Pair α) (h : p+2 ≤ q ∨ q+2 ≤ p) :
    peek (put a p v) q = peek a q := by
  simp only [peek,put]
  repeat' first | split | exact rfl | omega

theorem validStep (ok : l.checked) (h : Valid l supply a s) (step : Step l supply s t) :
    Valid l supply a t := by
  cases step with
  | @send k dest word fresh issued data =>
    refine ⟨h.1,?_⟩
    intro j p run
    have prev := h.2 j p run
    by_cases same : j = k
    · subst j
      rw [fresh] at prev
      simp only [start,ite_true]
      exact ⟨unique run issued,data,prev⟩
    simpa only [start,ite_eq_right same] using prev
  | @retire k dest word pending =>
    obtain ⟨issued,lb,ub,data⟩ := effect ok h pending
    constructor
    · intro i outside
      have b := h.1 i outside
      unfold Outside at outside
      simp only [commit,put,ite_eq_right (show i ≠ dest by omega),
        ite_eq_right (show i ≠ dest+1 by omega),b]
    intro j p run
    by_cases same : j = k
    · subst j
      obtain rfl := unique run issued
      simpa [commit,peek,put] using data
    have diff := disjoint ok issued run (Ne.symm same)
    simp only [commit,ite_eq_right same,untouched word diff]
    exact h.2 j p run

theorem invariant (ok : l.checked) (run : Run l supply a n s) : Valid l supply a s := by
  induction run with
  | begin => exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  | next _ step ih => exact validStep ok ih step

#print axioms invariant

def jobs (m : Nat) : List (Job m) :=
  (List.finRange (16*m)).flatMap fun b =>
    (List.finRange 512).flatMap fun t => (List.finRange 128).map fun r => (b,t,r)

theorem every (j : Job m) : j ∈ jobs m := by
  obtain ⟨b,t,r⟩ := j
  unfold jobs
  exact List.mem_flatMap.mpr ⟨b,by simp,List.mem_flatMap.mpr ⟨t,by simp,
    List.mem_map.mpr ⟨r,by simp,rfl⟩⟩⟩

theorem sizeOfBlocks {β γ : Type} (xs : List β) (f : β → List γ) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

theorem count (m : Nat) : (jobs m).length = 1048576*m := by
  unfold jobs
  rw [sizeOfBlocks _ _ (512*128) (by intro; rw [sizeOfBlocks _ _ 128 (by intro; simp)]; simp)]
  rw [List.length_finRange]
  omega

def weight : Phase α → Nat
  | .fresh => 2
  | .pending .. => 1
  | .done => 0

def cost (s : State m α) (js : List (Job m)) :=
  (js.map fun j => weight (s.stage j)).sum

def left (s : State m α) := cost s (jobs m)

theorem initial (a : Mem α) (m : Nat) : left (init m a) = 2097152*m := by
  have c (xs : List (Job m)) : cost (init m a) xs = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change 2 + cost (init m a) xs = 2*(xs.length+1)
      rw [ih]; omega
  rw [left,c,count]
  omega

theorem reduces (step : Step l supply s t) : left t < left s := by
  have changed : ∃ j, weight (t.stage j) < weight (s.stage j) ∧
      ∀ u, weight (t.stage u) ≤ weight (s.stage u) := by
    cases step with
    | @send k p v fresh _ _ =>
      refine ⟨k,by simp [start,fresh,weight],?_⟩
      intro u
      by_cases h : u = k <;> simp [start,h,fresh,weight]
    | @retire k p v pending =>
      refine ⟨k,by simp [commit,pending,weight],?_⟩
      intro u
      by_cases h : u = k <;> simp [commit,h,pending,weight]
  obtain ⟨k,drop,le⟩ := changed
  have dec (xs : List (Job m)) : cost t xs ≤ cost s xs ∧ (k ∈ xs → cost t xs < cost s xs) := by
    induction xs with
    | nil => exact ⟨Nat.le_refl _,by simp⟩
    | cons j xs ih =>
      change weight (t.stage j) + cost t xs ≤ weight (s.stage j) + cost s xs ∧
        (k ∈ j::xs → weight (t.stage j) + cost t xs < weight (s.stage j) + cost s xs)
      refine ⟨Nat.add_le_add (le j) ih.1,?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq|mem
      · subst j; exact Nat.add_lt_add_of_lt_of_le drop ih.1
      exact Nat.add_lt_add_of_le_of_lt (le j) (ih.2 mem)
  exact (dec _).2 (every k)

theorem bounded (run : Run l supply a n s) : n + left s ≤ 2097152*m := by
  induction run with
  | begin => rw [initial]; omega
  | next _ step ih => have := reduces step; omega

def Supplied (supply : Source m α) := ∀ j, ∃ v, supply j v

theorem advance (ok : l.checked) (src : Supplied supply) (s : State m α) :
    Finished s ∨ ∃ u, Step l supply s u := by
  by_cases done : Finished s
  · exact .inl done
  have someJob := Classical.not_forall.mp done
  obtain ⟨k,hk⟩ := someJob
  right
  cases eq : s.stage k with
  | done => exact False.elim (hk eq)
  | fresh =>
    obtain ⟨v,h⟩ := src k
    exact ⟨_,.send eq (existsAddr ok k) h⟩
  | pending p v => exact ⟨_,.retire eq⟩

theorem terminal (h : Finished s) : ¬ Step l supply s t := by
  intro step
  cases step with
  | @send k p v fresh _ _ => rw [h k] at fresh; cases fresh
  | @retire k p v pending => rw [h k] at pending; cases pending

inductive Steps (l : Launch m) (supply : Source m α) (s : State m α) :
    Nat → State m α → Prop
  | refl : Steps l supply s 0 s
  | next {n : Nat} {t u : State m α} : Steps l supply s n t → Step l supply t u → Steps l supply s (n+1) u

theorem finish (ok : l.checked) (src : Supplied supply) (s : State m α) :
    ∃ n t, Steps l supply s n t ∧ Finished t := by
  have more (d : Nat) (u : State m α) (steps : Steps l supply s d u) :
      ∃ n t, Steps l supply s n t ∧ Finished t := by
    suffices aux : ∀ k, ∀ d u, left u ≤ k → Steps l supply s d u →
        ∃ n t, Steps l supply s n t ∧ Finished t from aux _ d u (Nat.le_refl _) steps
    intro k
    induction k with
    | zero =>
      intro d u small prev
      rcases advance ok src u with done|⟨v,step⟩
      · exact ⟨_,_,prev,done⟩
      have := reduces step; omega
    | succ k ih =>
      intro d u small prev
      rcases advance ok src u with done|⟨v,step⟩
      · exact ⟨_,_,prev,done⟩
      exact ih _ _ (by have := reduces step; omega : left v ≤ k) (.next prev step)
  exact more _ _ .refl

theorem extend {d : Nat} (pre : Run l supply a n s) (later : Steps l supply s d t) :
    Run l supply a (n+d) t := by
  induction later with
  | refl => exact pre
  | next _ step ih => exact .next ih step

#print axioms finish
#print axioms bounded

def slot (i : Fin (256*m)) (z : Fin 4096) : Job m :=
  let j := writer m i z
  let h := Dispatch.writes output 4096 i.isLt z.isLt
  (⟨j.1,h.1⟩,⟨j.2.1,h.2.1⟩,⟨j.2.2,h.2.2.1⟩)

theorem mapped (ok : l.checked) (i : Fin (256*m)) (z : Fin 4096) :
    l.issue (slot i z) (atCell output 4096 i z) := ok.2.2.1 i z i.isLt z.isLt

theorem covers (ok : l.checked) (j : Job m) :
    ∃ i z, slot (m:=m) i z = j := by
  obtain ⟨i,z,hi,hz,eq,_⟩ := Dispatch.inside output 4096 (by decide) j.1.isLt
    j.2.1.isLt j.2.2.isLt
  refine ⟨⟨i,hi⟩,⟨z,hz⟩,?_⟩
  apply Classical.byContradiction
  intro neq
  have a := existsAddr ok j
  rw [eq] at a
  have h := disjoint ok (mapped ok ⟨i,hi⟩ ⟨z,hz⟩) a neq
  change atCell output 4096 i z + 2 ≤ atCell output 4096 i z ∨
    atCell output 4096 i z + 2 ≤ atCell output 4096 i z at h
  omega

theorem oneCell (ok : l.checked) {i u : Fin (256*m)} {z v : Fin 4096}
    (eq : slot i z = slot u v) : i = u ∧ z = v := by
  have a := mapped ok i z
  rw [eq] at a
  have atSame := unique a (mapped ok u v)
  unfold atCell at atSame
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

def Frame (l : Launch m) :=
  ∀ (α : Type) (supply : Source m α) (a : Mem α) n s, Run l supply a n s →
    n ≤ 2097152*m ∧ (∀ i, Outside m i → s.mem i = a i) ∧
    (∀ j p v, s.stage j = .pending p v →
      l.issue j p ∧ output ≤ p ∧ p+2 ≤ output+2*(256*m*4096) ∧ supply j v ∧
      peek s.mem p = peek a p) ∧
    (∀ j u p q v w, s.stage j = .pending p v → s.stage u = .pending q w →
      p < q+2 → q < p+2 → j = u) ∧
    (∀ i z, s.stage (slot i z) = .done →
      supply (slot i z) (peek s.mem (atCell output 4096 i z))) ∧
    (Supplied supply → (Finished s ↔ ∀ t, ¬Step l supply s t) ∧
      ∃ d t, Steps l supply s d t ∧ Run l supply a (n+d) t ∧ Finished t)

theorem frame (ok : l.checked) : Frame l := by
  intro α supply a n s run
  have valid := invariant ok run
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (bounded run),valid.1,?_,?_,?_,?_⟩
  · intro j p v pend
    obtain ⟨atP,lo,hi,val⟩ := effect ok valid pend
    have live := valid.2 j p atP
    rw [pend] at live
    exact ⟨atP,lo,hi,val,live.2.2⟩
  · intro j u p q v w left right a b
    apply Classical.byContradiction
    intro ne
    have no := disjoint ok (effect ok valid left).1 (effect ok valid right).1 ne
    omega
  · intro i z h
    have hit := valid.2 _ _ (mapped ok i z)
    rw [h] at hit
    exact hit
  intro provided
  obtain ⟨d,t,seq,done⟩ := finish ok provided s
  refine ⟨⟨fun f _ => terminal f,?_⟩,d,t,seq,extend run seq,done⟩
  intro stop
  rcases advance ok provided s with done|⟨v,go⟩
  · exact done
  exact False.elim (stop v go)

theorem equal (ok : l.checked) (run : Run l supply a n s) {n' : Nat}
    (other : Run l supply a n' t) (done : Finished s) (also : Finished t)
    (fixed : ∀ j v w, supply j v → supply j w → v = w) : s.mem = t.mem := by
  have one := invariant ok run
  have two := invariant ok other
  funext p
  by_cases hx : Outside m p
  · exact (one.1 p hx).trans (two.1 p hx).symm
  unfold Outside at hx
  let k := (p-output)/2
  let i : Fin (256*m) := ⟨k/4096,by unfold k; omega⟩
  let z : Fin 4096 := ⟨k%4096,by omega⟩
  let u := slot i z
  let addr := atCell output 4096 i z
  have read (r : State m α) (f : Finished r) (v : Valid l supply a r) :
      supply u (peek r.mem addr) := by
    have h := v.2 _ _ (mapped ok i z)
    rw [f (slot i z)] at h
    exact h
  have eq := fixed u _ _ (read s done one) (read t also two)
  have cases : p = addr ∨ p = addr+1 := by
    simp only [addr,atCell,i,k,z]
    omega
  rcases cases with h|h
  · rw [h]; exact congrArg Prod.fst eq
  rw [h]; exact congrArg Prod.snd eq

def Certified (c : Attention.Raw.Code) :=
  ∃ g, Entry.graph c = some g ∧ ∀ m, m ∈ Entry.heights → ∀ ext rows,
    (∀ y, y < m → rows (y*256) < 4) →
    let l : Launch m := ⟨c,g,ext,rows⟩
    l.checked ∧ Frame l ∧
    ∀ (α : Type) (supply : Source m α) (a : Mem α) n n' s t,
      (∀ j v w, supply j v → supply j w → v = w) →
      Run l supply a n s → Run l supply a n' t → Finished s → Finished t → s.mem = t.mem

theorem certify {c} (writes : GridWrite.Certified c) : Certified c := by
  obtain ⟨g,graph,w⟩ := writes
  refine ⟨g,graph,?_⟩
  intro m hm ext rows valid l
  have ok : l.checked := (w m hm ext rows).2 valid
  exact ⟨ok,frame ok,fun _ _ _ _ _ _ _ src run other h h' => equal ok run other h h' src⟩

#print axioms frame
#print axioms equal
#print axioms certify

end Hcu.Contiguous.WriteQueue
