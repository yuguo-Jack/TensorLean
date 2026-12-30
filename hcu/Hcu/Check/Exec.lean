import Hcu.Check.Dense

namespace Hcu.Attention.Exec

-- The only saved interval in these three functions is the LSE arm of
-- the dense forward epilogue. The save snapshots EXEC into s[0:1].
def saved (fwd : Bool) (i : Nat) := fwd && 856 ≤ i && i ≤ 876

inductive Op
  | save
  | restore
  | other (keeps01 : Bool)
  deriving Inhabited, DecidableEq

def decode (w : Nat) : Option Op := do
  if w == 0xbe80200c then return .save
  if w == 0x87fe007e then return .restore
  if Raw.branch w || w == 0xbf810000 || w == 0xbf8a0000 then return .other true
  if w/2^25 == 0x3e then guard ([0x44,0x4d,0xc1,0xca].contains (w/2^17%256))
  let mask ← Dense.clobber w
  guard (mask &&& Dense.regs 126 2 == 0)
  return .other (mask &&& 3 == 0)

def transfer (before after : Bool) : Op → Bool
  | .save => !before && after
  | .restore => before && !after
  | .other keeps => (before == after) && (!before || keeps)

def Targets (p : Nat → Bool) : Sync.Node → Bool
  | .halt => true
  | .barrier i => p i
  | .edge i j => p i && p j

def Edges (n : Sync.Node) (k : Nat) : Prop :=
  match n with
  | .halt => False
  | .barrier i => k = i
  | .edge i j => k = i ∨ k = j

def ok (code : Raw.Code) (fwd : Bool) (g : Sync.Graph) : Bool :=
  (List.range g.size).all fun i =>
    match decode (Raw.fst code i) with
    | none => false
    | some op => Targets (fun j => transfer (saved fwd i) (saved fwd j) op) g[i]!

-- The mask tested at save is arbitrary. Untracked scalar writes can
-- freely change the saved pair when it is dead.
abbrev Mask := BitVec 64
inductive Changes : Op → Mask → Mask → Mask → Mask → Prop
  | save (x y mask : Mask) : Changes .save x y (x &&& mask) x
  | restore (x y : Mask) : Changes .restore x y (x ||| y) y
  | keep (x y : Mask) : Changes (.other true) x y x y
  | write (x y z : Mask) : Changes (.other false) x y x z

inductive Reach (c : Raw.Code) (g : Sync.Graph) : Nat → Mask → Mask → Prop
  | start (y : Mask) : Reach c g 0 (-1) y
  | step {i j x y a b n op} (prior : Reach c g i x y) (node : g[i]? = some n)
      (edge : Edges n j) (instr : decode (Raw.fst c i) = some op)
      (changes : Changes op x y a b) : Reach c g j a b

def Inv (saved : Bool) (x y : Mask) := if saved then y = (-1) else x = (-1)

theorem transferSound {op x y a b f t} (h : Changes op x y a b)
    (rule : transfer f t op = true)
    (good : Inv f x y) : Inv t a b := by
  cases h <;> cases f <;> cases t <;> simp_all [transfer,Inv]
  all_goals bv_decide

theorem reachFull {c f g} (h : ok c f g = true) {i x y} (r : Reach c g i x y)
    :
    Inv (saved f i) x y := by
  simp only [ok,List.all_eq_true,List.mem_range] at h
  induction r with
  | start => simp [Inv,saved]
  | @step i j x y a b n op prior node edge instr changes ih =>
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have rule := h i lt
    simp only [instr,getElem!_pos g i lt,eq] at rule
    apply transferSound changes _ ih
    cases n with
    | halt => contradiction
    | barrier k => change j = k at edge; subst j; exact rule
    | edge k l =>
      change j = k ∨ j = l at edge
      simp only [Targets,Bool.and_eq_true] at rule
      rcases edge with rfl|rfl
      · exact rule.1
      · exact rule.2

def accepts (c : Raw.Code) (fwd : Bool) : Bool :=
  match Sync.graph c with
  | some g => ok c fwd g
  | none => false

def Full (c : Raw.Code) (fwd : Bool) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ i x y, Reach c g i x y → saved fwd i = false → x = -1

theorem certify {c fwd} (h : accepts c fwd = true) : Full c fwd := by
  unfold accepts at h
  cases e : Sync.graph c with
  | none => simp [e] at h
  | some g =>
    rw [e] at h
    refine ⟨g,e,?_⟩
    intro i x y r out
    simpa [Inv,out] using reachFull (g := g) (f := fwd) h r

end Hcu.Attention.Exec
