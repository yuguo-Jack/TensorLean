import Hcu.Sem.Rendezvous

namespace Hcu.Gfx.Order

/-- All addresses denote aligned 16-byte packets. LDS addresses are
CTA-local; output addresses belong to a single shared allocation. -/
structure Span where
  wave : Nat
  stop : Option Nat
  reads : Nat
  writes : Nat
  output : Nat
  deriving Inhabited, Repr

structure Round where
  bid : Nat
  pc : Option Nat
  spans : List Span
  deriving Inhabited, Repr

def targets (events : List Round) :=
  (events.flatMap Round.spans).filter fun x => x.output != 0

def stops (events : List Round) (bid : Nat) :=
  ((events.filter (fun e => e.bid == bid)).map Round.pc).reverse

def exitOK (events : List Round) (bid : Nat) : Bool :=
  match stops events bid with
  | none :: earlier => earlier.all Option.isSome
  | _ => false

def separate (f : Span → Nat) (s : Span) : List Span → Bool
  | [] => true
  | t :: ts => (f s &&& f t) == 0 && separate f s ts

def unique (f : Span → Nat) : List Span → Bool
  | [] => true
  | s :: ss => separate f s ss && unique f ss

def ready (r : Round) : Bool :=
  decide (r.spans.map Span.wave = [0,1,2,3]) &&
  r.spans.all (fun s => decide (s.stop = r.pc)) &&
  unique Span.writes r.spans &&
  r.spans.all fun s => r.spans.all fun t => (s.reads &&& t.writes) == 0

def audit (grid barriers : Nat) (events : List Round) : Bool :=
  events.length == grid+barriers &&
  (List.range grid).all (exitOK events) &&
  events.all (fun r => r.bid < grid && ready r) && unique Span.output (targets events)

def Apart (f : Span → Nat) (s t : Span) : Prop :=
  ∀ p, (f s).testBit p = true → (f t).testBit p = false

theorem apart {a b : Nat} (clear : a &&& b = 0) (p : Nat) (h : a.testBit p = true) :
    b.testBit p = false := by
  have := congrArg (fun k : Nat => k.testBit p) clear
  simpa [Nat.testBit_and,h] using this

theorem disjoint {f s ss} (ok : separate f s ss = true) :
    ∀ t ∈ ss, Apart f s t := by
  induction ss with
  | nil => simp
  | cons t ts ih =>
    simp only [separate,Bool.and_eq_true,beq_iff_eq] at ok
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact apart ok.1
    · exact ih ok.2 v h

theorem pairwise {f ss} (ok : unique f ss = true) : ss.Pairwise (Apart f) := by
  induction ss with
  | nil => exact .nil
  | cons t ts ih =>
    simp only [unique,Bool.and_eq_true] at ok
    exact .cons (disjoint ok.1) (ih ok.2)

variable {α : Type}

def put (f : Span → Nat) (value : Span → Nat → α) (mem : Nat → α) (s : Span) :=
  fun p => if (f s).testBit p then value s p else mem p

theorem reorder {f : Span → Nat} (v : Span → Nat → α) {xs ys : List Span}
    (order : xs.Perm ys) (free : xs.Pairwise (Apart f)) (m : Nat → α) :
    xs.foldl (put f v) m = ys.foldl (put f v) m := by
  induction order generalizing m with
  | nil => rfl
  | cons a _ ih => exact ih (List.pairwise_cons.mp free).2 _
  | swap x y rest =>
    have rel := (List.pairwise_cons.mp free).1 x (by simp)
    have comm : put f v (put f v m y) x = put f v (put f v m x) y := by
      funext p
      by_cases h : (f y).testBit p = true
      · simp [put,h,rel p h]
      · simp [put,h]
    simp only [List.foldl_cons,comm]
  | trans p q ih jh =>
    refine (ih free m).trans (jh (free.perm p ?_) m)
    intro x y h i b
    cases hz : (f x).testBit i
    · rfl
    · exact (Bool.false_ne_true ((h i hz).symm.trans b)).elim

theorem stable {p : Nat} {xs : List Span} (v : Span → Nat → α)
    (untouched : ∀ s ∈ xs, s.writes.testBit p = false) (m : Nat → α) :
    (xs.foldl (put Span.writes v) m) p = m p := by
  induction xs generalizing m with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons,ih (fun t ht => untouched t (by simp [ht]))]
    simp [put,untouched s (by simp)]

def Sync (r : Round) : Prop :=
  r.spans.map Span.wave = [0,1,2,3] ∧ (∀ s ∈ r.spans, s.stop = r.pc) ∧
  r.spans.Pairwise (Apart Span.writes) ∧
  ∀ s ∈ r.spans, ∀ t ∈ r.spans, ∀ p, s.reads.testBit p = true → t.writes.testBit p = false

-- A wave segment represents the finite work already executed up to its
-- barrier or halt. Extract the stop of this wave, not just the CTA label.
def segment (s : Span) : Rendezvous.Trace :=
  (s.wave,true) :: ((s.stop.toList).map fun pc => (pc,false))

def traceFor (w : Nat) (rs : List Round) : Rendezvous.Trace :=
  rs.flatMap fun r => (r.spans.filter (fun s => s.wave == w)).flatMap segment

def traces (rs : List Round) : Rendezvous.Group := [0,1,2,3].map (fun w => traceFor w rs)

theorem segmentFor {r} (h : Sync r) {w : Nat} (hw : w ∈ [0,1,2,3]) :
    ∃ s, r.spans.filter (fun t => t.wave == w) = [s] ∧ s.stop = r.pc := by
  have keys : (r.spans.filter (fun t => t.wave == w)).map Span.wave = [w] := by
    change (r.spans.filter ((fun i => i == w) ∘ Span.wave)).map Span.wave = [w]
    rw [← List.filter_map,h.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> rfl
  cases eq : r.spans.filter (fun t => t.wave == w) with
  | nil => simp [eq] at keys
  | cons s rest =>
    simp [eq] at keys
    refine ⟨s,by simp [keys],h.2.1 s ?_⟩
    have mem : s ∈ r.spans.filter (fun t => t.wave == w) := by simp [eq]
    exact (List.mem_filter.mp mem).1

theorem coherent {rs : List Round} (h : ∀ r ∈ rs, Sync r)
    {w : Nat} (hw : w ∈ [0,1,2,3]) :
    Rendezvous.barriers (traceFor w rs) = rs.filterMap Round.pc := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨s,eq,pc⟩ := segmentFor (h r (by simp)) hw
    have tail := ih (fun a ha => h a (by simp [ha]))
    unfold traceFor at *
    cases e : r.pc <;> simp [eq,segment,pc,e,Rendezvous.barriers,tail]

theorem noStall {rs : List Round} (h : ∀ r ∈ rs, Sync r) :
    Rendezvous.Safe (traces rs) := by
  apply Rendezvous.safe
  refine ⟨rs.filterMap Round.pc,?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact coherent h hi

def Safe (grid barriers : Nat) (events : List Round) : Prop :=
  events.length = grid+barriers ∧
  (∀ bid, bid < grid → ∃ earlier, stops events bid = none :: earlier ∧
    ∀ pc ∈ earlier, pc.isSome = true) ∧
  (∀ r ∈ events, r.bid < grid ∧ Sync r) ∧
  (targets events).Pairwise (Apart Span.output) ∧
  ∀ bid, bid < grid → Rendezvous.Safe (traces (events.filter fun r => r.bid == bid))

theorem certify {n b es} (ok : audit n b es = true) : Safe n b es := by
  simp only [audit,ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
             List.mem_range,decide_eq_true_eq] at ok
  have synced : ∀ r ∈ es, r.bid < n ∧ Sync r := by
    intro r hr
    obtain ⟨lt,⟨⟨⟨waves,pc⟩,one⟩,both⟩⟩ := ok.1.2 r hr
    exact ⟨lt,waves,pc,pairwise one,fun s hs t ht => apart (both s hs t ht)⟩
  refine ⟨ok.1.1.1,?_,synced,pairwise ok.2,?_⟩
  · intro bid h
    have last := ok.1.1.2 bid h
    unfold exitOK at last
    split at last
    · exact ⟨_,by assumption,List.all_eq_true.mp last⟩
    · contradiction
  · intro bid _
    exact noStall (fun r hr => (synced r (List.mem_filter.mp hr).1).2)

theorem swapWaves {r : Round} (sync : Sync r) (init : Nat → α)
    (v : Span → Nat → α) {ys : List Span} (permutation : r.spans.Perm ys) :
    r.spans.foldl (put Span.writes v) init = ys.foldl (put Span.writes v) init ∧
    ∀ s ∈ r.spans, ∀ p, s.reads.testBit p = true → ∀ pre : List Span,
      List.IsPrefix pre ys → (pre.foldl (put Span.writes v) init) p = init p := by
  refine ⟨reorder v permutation sync.2.2.1 init,?_⟩
  intro s hs p read pre sub
  exact stable v (fun t ht => sync.2.2.2 s hs t
    (permutation.mem_iff.mpr (sub.subset ht)) p read) init

end Hcu.Gfx.Order
