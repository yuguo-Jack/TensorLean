import Hcu.Check.Raw

namespace Hcu.Attention.Sync

inductive Node
  | halt
  | barrier (next : Nat)
  | edge (left right : Nat)
  deriving Inhabited, DecidableEq

abbrev Graph := Array Node
abbrev Labels := Array (Nat × Nat)

-- Convert DTK rows to relative word offsets, then resolve every SOPP jump.
def graph (code : Raw.Code) : Option Graph := do
  let mut entry := Array.replicate (2*code.size) (none : Option Nat)
  let mut pc := 0
  for i in [:code.size] do
    entry := entry.set! pc (some i)
    pc := pc + if code[i]! < Raw.radix then 1 else 2
  pc := 0
  let mut g := #[]
  for i in [:code.size] do
    let w := Raw.fst code i
    if w == 0xbf810000 then g := g.push Node.halt
    else if w == 0xbf8a0000 then g := g.push (.barrier (i+1))
    else if Raw.branch w then
      let dest ← Gfx.target pc (w%65536)
      let some j ← entry[dest]? | none
      g := g.push (.edge (if w/65536 == 0xbf82 then j else i+1) j)
    else g := g.push (.edge (i+1) (i+1))
    pc := pc + if code[i]! < Raw.radix then 1 else 2
  return g

def label (l : Labels) (i : Nat) := (l[i]?.getD (0,0)).1
def rank (l : Labels) (i : Nat) := (l[i]?.getD (0,0)).2
def silent (l : Labels) (i j : Nat) :=
  label l i = label l j ∧ rank l j < rank l i

def Local (l : Labels) (i : Nat) : Node → Prop
  | .halt => label l i = 0
  | .barrier j => label l i = i+1 ∧ j < l.size
  | .edge a b => a < l.size ∧ b < l.size ∧
    ((label l i = i+1 ∧ a ≠ b) ∨ (silent l i a ∧ silent l i b))

instance (l : Labels) (i : Nat) (n : Node) : Decidable (Local l i n) := by
  cases n <;> simp only [Local,silent] <;> infer_instance

def ok (g : Graph) (l : Labels) : Bool :=
  g.size == l.size && (List.range g.size).all fun i => decide (Local l i g[i]!)

def Valid (g : Graph) (l : Labels) := ∀ i n, g[i]? = some n → Local l i n

theorem valid {g l} (h : ok g l = true) : Valid g l := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  intro i n eq
  obtain ⟨lt,rfl⟩ := getElem?_eq_some_iff.mp eq
  simpa [getElem!_pos g i lt] using h.2 i lt

-- Silent edges do not consume a choice. Their rank strictly decreases.
-- A choice records an actual branch outcome, not a guessed barrier list.
inductive Path (g : Graph) (l : Labels) : Nat → List Bool → List Nat → Prop
  | halt {i} (atPC : g[i]? = some .halt) : Path g l i [] []
  | sync {i j bs ps} (atPC : g[i]? = some (.barrier j)) (rest : Path g l j bs ps) :
      Path g l i bs (i::ps)
  | step {i a b bs ps} (atPC : g[i]? = some (.edge a b)) (skip : label l i ≠ i+1)
      (x : Bool) (rest : Path g l (if x then b else a) bs ps) : Path g l i bs ps
  | test {i a b bs ps} (atPC : g[i]? = some (.edge a b)) (visible : label l i = i+1)
      (x : Bool) (rest : Path g l (if x then b else a) bs ps) : Path g l i (x::bs) ps

inductive Reduced (g : Graph) (l : Labels) : Nat → List Bool → List Nat → Prop
  | halt : Reduced g l 0 [] []
  | sync {i j bs ps} (atPC : g[i]? = some (.barrier j)) (rest : Reduced g l (label l j) bs ps) :
      Reduced g l (i+1) bs (i::ps)
  | test {i a b bs ps} (atPC : g[i]? = some (.edge a b)) (x : Bool)
      (rest : Reduced g l (label l (if x then b else a)) bs ps) :
      Reduced g l (i+1) (x::bs) ps

theorem descends {g l} (h : Valid g l) {i a b} (atPC : g[i]? = some (.edge a b))
    (skip : label l i ≠ i+1) (x : Bool) : silent l i (if x then b else a) := by
  have e := ((h _ _ atPC).2.2).resolve_left fun p => skip p.1
  split
  · exact e.2
  · exact e.1

theorem reduce {g l} (h : Valid g l) {i bs ps} (p : Path g l i bs ps) :
    Reduced g l (label l i) bs ps := by
  induction p with
  | halt atPC =>
    have e : label l _ = 0 := h _ _ atPC
    rw [e]
    exact .halt
  | sync atPC _ ih =>
    rw [(h _ _ atPC).1]
    exact .sync atPC ih
  | step atPC skip x _ ih =>
    rw [(descends h atPC skip x).1]
    exact ih
  | test atPC visible x _ ih =>
    rw [visible]
    exact .test atPC x ih

theorem deterministic {g l i bs ps qs}
    (p : Reduced g l i bs ps) (q : Reduced g l i bs qs) : ps = qs := by
  induction p generalizing qs with
  | halt => cases q; rfl
  | sync atPC _ ih =>
    cases q with
    | sync atPC' rest =>
      rw [atPC] at atPC'
      cases atPC'
      exact congrArg (List.cons _) (ih rest)
    | test atPC' => simp [atPC] at atPC'
  | test atPC _ _ ih =>
    cases q with
    | sync atPC' => simp [atPC] at atPC'
    | test atPC' _ rest =>
      rw [atPC] at atPC'
      cases atPC'
      exact ih rest

def Agreement (g : Graph) (l : Labels) :=
  ∀ i bs ps qs, Path g l i bs ps → Path g l i bs qs → ps = qs

theorem agreement {g l} (h : Valid g l) : Agreement g l :=
  fun _ _ _ _ p q => deterministic (reduce h p) (reduce h q)

def accepts (c : Raw.Code) (l : Labels) : Bool :=
  match graph c with
  | none => false
  | some g => ok g l

def Checked (c : Raw.Code) (l : Labels) : Prop :=
  ∃ g, graph c = some g ∧ Valid g l ∧ Agreement g l

theorem certify {c l} (ok : accepts c l = true) : Checked c l := by
  unfold accepts at ok
  cases ha : graph c with
  | none => simp [ha] at ok
  | some g =>
    rw [ha] at ok
    exact ⟨g,ha,valid ok,agreement (valid ok)⟩

end Hcu.Attention.Sync
