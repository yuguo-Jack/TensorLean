import Hcu.ISA.PingPong
import Hcu.Sem.PingPong

namespace Hcu.PingPong

def trace (ws : List Nat) (c : Bool) (n g : Nat) :=
  (body ws c (g == 0) (g+1 == n)).getD []

-- Header state of a participating lane. s4 and v1 increment modulo 2^32.
inductive Reached (ws : List Nat) (n lane : Nat) (c : Bool) : Nat → Nat → Nat → Prop
  | start (nz : n ≠ 0) (init : entry ws c false = some [.init,.header]) :
      Reached ws n lane c 0 0 lane
  | step {g s v : Nat} (before : Reached ws n lane c g s v)
      (ops : List Op) (run : body ws c (s == 0) ((s+1)%2^32 == n) = some ops)
      (inc : .inc ∈ ops) (again : .header ∈ ops) :
      Reached ws n lane c (g+1) ((s+1)%2^32) ((v+64)%2^32)

variable {ws : List Nat} {n g lane : Nat}

theorem headers (h : Paths ws) (size : n ≤ 2^26) (hl : lane < 64) (c : Bool)
    (hg : g < n) : Reached ws n lane c g g (64*g+lane) := by
  induction g with
  | zero =>
    simpa using Reached.start (n := n) (lane := lane) (by omega) (h.1 c false)
  | succ g ih =>
    have eq : (g+1)%2^32 = g+1 := Nat.mod_eq_of_lt (by omega)
    have bound : (64*g+lane+64)%2^32 = 64*(g+1)+lane := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have test : ((g+1)%2^32 == n) = false := by simp [eq, show g+1 ≠ n by omega]
    have inc : ∀ r f : Bool, Op.inc ∈ expected r f false := by decide
    have next : ∀ r f : Bool, Op.header ∈ expected r f false := by decide
    have step := Reached.step (ih (by omega)) _
      (show body ws c (g == 0) ((g+1)%2^32 == n) = some (expected c (g == 0) false) by
        rw [test]; exact h.2 _ _ _) (inc _ _) (next _ _)
    rwa [eq,bound] at step

theorem finish (h : Paths ws) (size : n ≤ 2^26) (c : Bool) (last : g+1 = n) :
    ∃ ops, body ws c (g == 0) ((g+1)%2^32 == n) = some ops ∧
      .halt ∈ ops ∧ .header ∉ ops := by
  have endOps : ∀ r f : Bool, Op.halt ∈ expected r f true ∧ Op.header ∉ expected r f true :=
    by decide
  refine ⟨_,h.2 _ _ _,?_⟩
  rw [Nat.mod_eq_of_lt (by omega), last, beq_self_eq_true]
  exact endOps _ _

def Before (xs : List Op) (a b : Op) : Prop :=
  xs.idxOf a < xs.idxOf b ∧ xs.idxOf b < xs.length

instance (xs : List Op) (a b : Op) : Decidable (Before xs a b) := by
  unfold Before; infer_instance

-- A clock for one LDS word. 'atOp' at waits denotes retirement, not issue.
-- Only constrain an event once its presence/order has been proved from the path.
structure Clock (ws : List Nat) (n : Nat) where
  atOp : Bool → Nat → Op → Nat
  gate : Nat → Nat
  write : Nat → Nat
  complete : Nat → Op → Nat
  order : ∀ c g a b, g < n → Before (trace ws c n g) a b → atOp c g a < atOp c g b
  arrive : ∀ c g, g < n → .barrier ∈ trace ws c n g → atOp c g .barrier ≤ gate g
  resume : ∀ c g a, g < n → Before (trace ws c n g) .barrier a → gate g < atOp c g a
  next : ∀ c g a, g+1 < n → .barrier ∈ trace ws c n g → a ∈ trace ws c n (g+1) →
    gate g < atOp c (g+1) a
  -- Zero counter waits bound completion in the issuing wave.
  writeWait : ∀ g, g < n → Before (trace ws false n g) .write .both →
    atOp false g .write ≤ write g ∧ write g ≤ atOp false g .both
  readWait : ∀ g a b, g < n → (a,b) ∈ [(Op.readPrev,Op.lgkm),(.readLast,.lastWait)] →
    Before (trace ws true n g) a b →
    atOp true g a ≤ complete g a ∧ complete g a ≤ atOp true g b

private theorem tr (h : Paths ws) (c : Bool) (n g : Nat) :
    trace ws c n g = expected c (g == 0) (g+1 == n) := by
  simp [trace,h.2]

private theorem writes (h : Paths ws) (n g : Nat) :
    let xs := trace ws false n g
    Before xs .load .vm ∧ Before xs .vm .write ∧ Before xs .write .both ∧
    Before xs .both .barrier ∧ Op.write ∈ xs ∧ Op.barrier ∈ xs := by
  rw [tr h]
  generalize (g == 0) = f
  generalize (g+1 == n) = l
  cases f <;> cases l <;> decide

private theorem reads (h : Paths ws) (n g : Nat) :
    let xs := trace ws true n (g+1)
    Before xs .readPrev .lgkm ∧ Before xs .lgkm .storePrev ∧
    Before xs .lgkm .barrier ∧ Op.readPrev ∈ xs ∧ Op.barrier ∈ xs := by
  rw [tr h, show (g+1 == 0) = false by simp]
  generalize (g+1+1 == n) = l
  cases l <;> decide

private theorem drain (h : Paths ws) (n g : Nat) (e : g+1 = n) :
    let xs := trace ws true n g
    Before xs .barrier .readLast ∧ Before xs .readLast .lastWait ∧
    Before xs .lastWait .storeLast := by
  rw [tr h, show (g+1 == n) = true by simp [e]]
  generalize (g == 0) = f
  cases f <;> decide

private theorem gates (h : Paths ws) (n g : Nat) : Op.barrier ∈ trace ws true n g := by
  rw [tr h]
  generalize (g == 0) = f
  generalize (g+1 == n) = l
  cases f <;> cases l <;> decide

-- The per-generation schedule is derived; no assumption about which
-- generation a read observes is used to build it.
def schedule (h : Paths ws) (t : Clock ws n) : Schedule n where
  write := t.write
  gate := t.gate
  read g := if g+1 = n then t.atOp true g .readLast else t.atOp true (g+1) .readPrev
  done g := if g+1 = n then t.complete g .readLast else t.complete (g+1) .readPrev
  issued g hg := by
    obtain ⟨_,_,w,b,_,bar⟩ := writes h n g
    exact Nat.lt_of_le_of_lt (t.writeWait g hg w).2
      (Nat.lt_of_lt_of_le (t.order _ _ _ _ hg b) (t.arrive _ _ hg bar))
  released g hg := by
    split
    · exact t.resume _ _ _ hg (drain h n g (by assumption)).1
    · exact t.next true g .readPrev (by omega) (gates h n g) (reads h n g).2.2.2.1
  duration g hg := by
    split
    · exact (t.readWait g _ _ hg (by decide) (drain h n g (by assumption)).2.1).1
    · exact (t.readWait (g+1) _ _ (by omega) (by decide) (reads h n g).1).1
  advance g hg := by
    have prev := (writes h n g).2.2.2.2.2
    obtain ⟨_,_,w,_,mem,_⟩ := writes h n (g+1)
    exact Nat.lt_of_lt_of_le (t.next _ _ _ hg prev mem) (t.writeWait _ hg w).1
  consumed g hg := by
    rw [ite_eq_right (by omega : g+1 ≠ n)]
    obtain ⟨r,_,b,_,bar⟩ := reads h n g
    exact Nat.lt_of_le_of_lt (t.readWait _ _ _ hg (by decide) r).2
      (Nat.lt_of_lt_of_le (t.order _ _ _ _ hg b) (t.arrive _ _ hg bar))

end Hcu.PingPong

namespace Hcu.PingPong
variable {ws : List Nat} {n g lane : Nat}

private def skew (c : Bool) (g : Nat) := if c && g == 0 then 3 else 0

private def stamp (ws : List Nat) (n : Nat) (c : Bool) (g : Nat) (a : Op) :=
  20*g + skew c g + (trace ws c n g).idxOf a

private theorem rank (h : Paths ws) (n g : Nat) (c : Bool) :
    stamp ws n c g .barrier = 20*g+5 := by
  unfold stamp skew
  rw [tr h]
  generalize (g == 0) = f
  generalize (g+1 == n) = l
  rw [Nat.add_assoc]
  apply congrArg (20*g + ·)
  cases c <;> cases f <;> cases l <;> decide

-- A witness rules out a vacuous universal quantification over clocks.
def exampleClock (h : Paths ws) (n : Nat) : Clock ws n where
  atOp := stamp ws n
  gate g := 20*g+5
  write g := stamp ws n false g .write
  complete := stamp ws n true
  order c g a b _ ord := Nat.add_lt_add_left ord.1 _
  arrive c g _ _ := Nat.le_of_eq (rank h n g c)
  resume c g a _ ord := by
    rw [← rank h n g c]
    exact Nat.add_lt_add_left ord.1 _
  next c g a _ _ _ := by unfold stamp; omega
  writeWait g _ ord := ⟨Nat.le_refl _,Nat.le_of_lt (Nat.add_lt_add_left ord.1 _)⟩
  readWait g _ _ _ _ ord := ⟨Nat.le_refl _,Nat.le_of_lt (Nat.add_lt_add_left ord.1 _)⟩

def slot (g i : Nat) := ((g &&& 1) <<< 8) ||| (i <<< 2)

theorem slot_eq (g i : Nat) (hi : i < 64) : slot g i = address g i := by
  have small : i <<< 2 < 2^8 := by rw [Nat.shiftLeft_eq]; omega
  unfold slot address
  rw [← Nat.shiftLeft_add_eq_or_of_lt small, show g &&& 1 = g%2 from
    Nat.and_two_pow_sub_one_eq_mod g 1, Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

-- Consumer v1 contains 64*(g+1)+lane in the steady state, whereas
-- the drain reconstructs the offset from s6=n-1 and v3.
def outIndex (n g lane : Nat) :=
  if g+1 = n then ((n-1) <<< 6) ||| lane else 64*(g+1)+lane-64

theorem output (hg : g < n) (hl : lane < 64) :
    outIndex n g lane = 64*g + lane ∧ outIndex n g lane < 64*n := by
  have h : lane < 2^6 := hl
  unfold outIndex
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  split <;> omega

-- Reads-from rule stated in terms of physical byte addresses, without
-- assuming the generation, the writer lane or even their existence.
def Reads (s : Schedule n) (g lane w i : Nat) : Prop :=
  w < n ∧ i < 64 ∧ slot w i = slot g ((lane+1)%64) ∧ s.write w < s.read g ∧
  ∀ j k, j < n → k < 64 → slot j k = slot g ((lane+1)%64) →
    s.write j < s.read g → s.write j ≤ s.write w

theorem origin (s : Schedule n) (hg : g < n) (lane w i : Nat) :
    Reads s g lane w i ↔ w = g ∧ i = (lane+1)%64 := by
  have hl : (lane+1)%64 < 64 := by omega
  constructor
  · rintro ⟨hw,hi,eq,prior,latest⟩
    rw [slot_eq w i hi,slot_eq g _ hl, same_word hi hl] at eq
    refine ⟨source s hg ⟨hw,eq.1,prior,?_⟩,eq.2⟩
    intro j hj parity before
    apply latest j _ hj hl _ before
    rw [slot_eq j _ hl,slot_eq g _ hl,same_word hl hl]
    exact ⟨parity,rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨hg,hl,rfl,publish s _ hg,?_⟩
    intro j k hj hk eq before
    rw [slot_eq j k hk,slot_eq _ _ hl,same_word hk hl] at eq
    exact (current s hg).2.2.2 j hj eq.1 before

def Correct (ws : List Nat) : Prop :=
  Paths ws ∧ ∀ n, n ≤ 2^26 →
    Nonempty (Clock ws n) ∧
    (∀ c, n = 0 → entry ws c true = some [.init,.halt]) ∧
    (∀ c g, g+1 = n → ∃ ops, body ws c (g == 0) ((g+1)%2^32 == n) = some ops ∧
      .halt ∈ ops ∧ .header ∉ ops) ∧
    ∀ g lane, g < n → lane < 64 →
      (∀ c, Reached ws n lane c g g (64*g+lane)) ∧
      outIndex n g lane = 64*g+lane ∧ outIndex n g lane < 64*n ∧
      slot g lane + 4 ≤ 512 ∧
      ∀ t : Clock ws n, ∃ s : Schedule n, s.write = t.write ∧ s.gate = t.gate ∧
        s.read g = (if g+1 = n then t.atOp true g .readLast else t.atOp true (g+1) .readPrev) ∧
        s.done g = (if g+1 = n then t.complete g .readLast else t.complete (g+1) .readPrev) ∧
        (∀ w i, Reads s g lane w i ↔ w = g ∧ i = (lane+1)%64) ∧
        ∀ h, g < h → h < n → h%2 = g%2 → s.done g < s.write h

theorem checked (h : Paths ws) : Correct ws := by
  refine ⟨h,?_⟩
  intro n size
  refine ⟨⟨exampleClock h n⟩,fun c _ => h.1 c true,fun c _ => finish h size c,?_⟩
  intro g lane hg hl
  obtain ⟨eq,small⟩ := output hg hl
  refine ⟨fun c => headers h size hl c hg,eq,small,?_,?_⟩
  · rw [slot_eq _ _ hl]; exact (coverage g lane hl).1
  intro t
  exact ⟨schedule h t,rfl,rfl,rfl,rfl,origin _ hg lane,fun _ lt valid same =>
    reuse _ lt valid same.symm⟩

end Hcu.PingPong
