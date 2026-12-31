import Hcu.Check.Exec

namespace Hcu.Attention.Reconverge
open Exec

-- Backwards demands. In cover r the two masks may overlap, but
-- together they must cover all 64 lanes. Only ordinary even-aligned
-- SGPR pairs are saved. Each pair is named by its low register.
inductive Fact
  | free | full | saved (r : Nat) | cover (r : Nat)
  deriving Inhabited, DecidableEq, Repr

inductive Action
  | save (r : Nat)
  | copy (r : Nat)
  | flip (r : Nat)
  | merge (r : Nat)
  | swap (r : Nat)
  | narrow
  | restore (r : Nat)
  | keep (writes : Nat)
  | havoc
  deriving Inhabited, DecidableEq, Repr

structure State where
  active : Mask
  pair : Nat → Mask

def holds (s : State) : Fact → Prop
  | .free => True
  | .full => s.active = -1
  | .saved r => s.pair r = -1
  | .cover r => s.active ||| s.pair r = -1

def untouched (writes r : Nat) := writes &&& Dense.regs r 2 == 0

-- extra supplies arbitrary overwritten values and the masks made
-- by comparisons. Both arms of every conditional remain possible.
def step (s extra : State) : Action → State
  | .save r => ⟨s.active &&& extra.active,fun i => if i = r then s.active else s.pair i⟩
  | .copy r => ⟨s.active,fun i => if i = r then s.active else s.pair i⟩
  | .flip r => ⟨s.active,fun i => if i = r then s.active ^^^ s.pair r else s.pair i⟩
  | .merge r => ⟨s.active ||| s.pair r,fun i => if i = r then s.active else s.pair i⟩
  | .swap r => ⟨s.active ^^^ s.pair r,s.pair⟩
  | .narrow => ⟨extra.active,s.pair⟩
  | .restore r => ⟨s.active ||| s.pair r,s.pair⟩
  | .keep w => ⟨s.active,fun i => if untouched w i then s.pair i else extra.pair i⟩
  | .havoc => extra

-- A missing rule is a rejection whenever the successor needs a fact.
def before : Action → Fact → Option Fact
  | _, .free => some .free
  | .keep _, .full | .copy _, .full | .flip _, .full => some .full
  | .restore r, .full | .merge r, .full => some (.cover r)
  | .keep w, .saved r => if untouched w r then some (.saved r) else none
  | .keep w, .cover r => if untouched w r then some (.cover r) else none
  | .save a, .saved r | .copy a, .saved r => if a = r then some .full else none
  | .save a, .cover r | .copy a, .cover r | .swap a, .cover r =>
    if a = r then some .full else none
  | .flip a, .cover r => if a = r then some (.saved r) else none
  | .narrow, .cover r => some (.saved r)
  | _, _ => none

theorem transfer {s : State} {a : Action} {p q : Fact}
    (rule : before a q = some p) (good : holds s p) (extra : State) :
    holds (step s extra a) q := by
  cases q with
  | free => trivial
  | _ =>
    cases a <;> simp only [before] at rule <;> try contradiction
    all_goals try split at rule <;> try contradiction
    all_goals cases rule
    all_goals simp_all [holds,step]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i
      simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_xor]
      have one : (0xffffffffffffffff#64).getLsbD i = decide (i < 64) :=
        BitVec.getLsbD_allOnes (v := 64) (i := i)
      rw [one]
      grind

-- Extend the dense scalar clobber decoder with operations present
-- only in the larger causal, mixed-precision or variable-length code.
def effects (w : Nat) : Option Nat := do
  if Raw.branch w || w == 0xbf8a0000 then return 0
  let hi := w/65536
  let dst := hi%128
  if [0xb700,0x8300,0x8400,0xb000].contains (hi-dst) ||
      (hi-dst == 0xbe80 && w/256%256 == 4) then return Dense.regs dst 1
  if [0xd119,0xd11c].contains hi then return Dense.regs (w/256%128) 2
  if [0xd0ca,0xd0c6,0xd0c1].contains hi then return Dense.regs (w%256) 2
  if hi == 0xd289 then return Dense.regs (w%256) 1
  if [0xdc7c,0xd1ff,0xd201,0xd296,0xd200,0xffd0,0xd28a].contains hi ||
      [12,13,54].contains (w/2^25) then return 0
  if w/2^25 == 0x3e then guard ([0x42,0x44,0x4d,0xc1,0xc3,0xc4,0xc6,0xca].contains (w/2^17%256))
  Dense.clobber w

def decode (w : Nat) : Action := Id.run do
  let r := w/65536%128
  let t := w/256%256
  if r < 104 && r%2 == 0 then
    if w/256 == 0xbe8020+256*r then return .save r
    if w == 0xbe80017e + 65536*r then return .copy r
    if w == 0x8880007e + 65792*r then return .flip r
    if w == 0xbe802100 + 65537*r then return .merge r
  if w/256 == 0xbefe01 then return .narrow
  if t < 104 && t%2 == 0 then
    if w == 0x88fe007e + 256*t then return .swap t
    if w == 0x87fe007e + 256*t then return .restore t
  let some mask := effects w | return .havoc
  if mask &&& Dense.regs 126 2 != 0 then return .havoc
  return .keep mask

abbrev Labels := Array Fact

def expand (runs : List (Nat × Nat)) : Labels :=
  (runs.flatMap fun e => List.replicate e.1 (match e.2 with
    | 0 => .free
    | 1 => .full
    | k+2 => if k%2 = 0 then .saved (k/2) else .cover (k/2))).toArray

def label (l : Labels) (i : Nat) := l[i]?.getD .free

def required (w : Nat) := Raw.matrix w || w == 0xbf8a0000

def ruleFor (a : Action) (p q : Fact) : Bool := decide (q = .free ∨ before a q = some p)

def ok (c : Raw.Code) (g : Sync.Graph) (l : Labels) : Bool :=
  decide (g.size = c.size ∧ l.size = c.size ∧ label l 0 = .full) &&
  (List.range g.size).all fun i =>
    (!required (Raw.fst c i) || decide (label l i = .full)) &&
    Targets (fun j => ruleFor (decode (Raw.fst c i)) (label l i) (label l j)) g[i]!

inductive Reaches (c : Raw.Code) (g : Sync.Graph) : Nat → State → Prop
  | start (y : Nat → Mask) : Reaches c g 0 ⟨-1,y⟩
  | advance {i j s n} (prior : Reaches c g i s) (node : g[i]? = some n)
      (edge : Edges n j) (extra : State) :
      Reaches c g j (step s extra (decode (Raw.fst c i)))

theorem invariant {c g l} (yes : ok c g l = true) {i s} (r : Reaches c g i s) :
    holds s (label l i) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at yes
  induction r with
  | start => rw [yes.1.2.2]; rfl
  | @advance i j s n prior node edge extra ih =>
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have rule := (yes.2 i lt).2
    simp only [getElem!_pos g i lt,eq] at rule
    have each : ruleFor (decode (Raw.fst c i)) (label l i) (label l j) = true := by
      cases n with
      | halt => contradiction
      | barrier k => change j = k at edge; subst j; exact rule
      | edge k m =>
        change j = k ∨ j = m at edge
        simp only [Targets,Bool.and_eq_true] at rule
        rcases edge with rfl|rfl
        · exact rule.1
        · exact rule.2
    simp only [ruleFor,decide_eq_true_eq] at each
    rcases each with free|rule
    · rw [free]; trivial
    · exact transfer rule ih extra

def accepts (c : Raw.Code) (l : Labels) : Bool :=
  match Sync.graph c with
  | some g => ok c g l
  | none => false

def FullWave (c : Raw.Code) :=
  ∃ g, Sync.graph c = some g ∧ g.size = c.size ∧
    ∀ i s, i < c.size → Reaches c g i s → required (Raw.fst c i) = true → s.active = -1

theorem certify {c l} (h : accepts c l = true) : FullWave c := by
  unfold accepts at h
  cases e : Sync.graph c with
  | none => simp [e] at h
  | some g =>
    rw [e] at h
    change ok c g l = true at h
    have inv := @invariant c g l h
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
    refine ⟨g,e,h.1.1,?_⟩
    intro i s lt reach req
    have full := (h.2 i (h.1.1.symm ▸ lt)).1
    simp [req] at full
    have good := inv reach
    rw [full] at good
    exact good

end Hcu.Attention.Reconverge
