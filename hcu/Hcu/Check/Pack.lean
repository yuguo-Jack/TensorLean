import Hcu.Check.Dense

namespace Hcu.Attention.Pack

-- A 32-bit store reads a packed pair. All PCs are instruction ordinals
-- relative to the beginning of the selected FlashAttention function.
structure Route where
  store : Nat
  data : Nat
  pack : Nat
  lo : Nat
  hi : Nat
  left : Nat
  x : Nat
  right : Nat
  y : Nat
  deriving Inhabited, Repr

def ordered (r : Route) :=
  r.left < r.pack ∧ r.right < r.pack ∧ r.left ≠ r.right ∧ r.pack < r.store ∧
  r.lo ≠ r.hi ∧ r.lo < 256 ∧ r.hi < 256 ∧ r.data < 256 ∧ r.x < 256 ∧ r.y < 256

instance (r : Route) : Decidable (ordered r) := by unfold ordered; infer_instance

-- Supported straight-line epilogue. Other instructions are allowed to
-- produce arbitrary values in exactly their written VGPR range.
def unaffected (w v : Nat) : Bool :=
  let op := w/2^25
  let d := w/2^17%256
  -- Scalar address preparation may interleave two independent BF16
  -- store streams. No vector destination and no write to EXEC.
  let hi := w/65536
  if hi == 0xdc70 || (hi == 0xd289 && w%256 < 104) then true
  else if [0x8000,0x8100,0x8200,0x8e80,0x9200,0x9600].contains (hi-hi%128)
      && hi%128 < 103 then true
  else if [0xd1e8,0xd28f].contains (w/65536) then
    let z := w%256
    v != z && v != z+1
  else if op == 63 then
    [1,83].contains (w/512%256) && v != d
  else [5,18,19,20,25,28,52].contains op && v != d

def keeps (c : Raw.Code) (start use v : Nat) : Bool :=
  (List.range use).all fun pc => pc ≤ start || unaffected (Raw.fst c pc) v

def low (r : Route) := 0x7e00a700 + 2^17*r.lo + r.x
def upper (r : Route) := Raw.two (0x7e00a6f9 + 2^17*r.hi) (0x60500+r.y)
def join (r : Route) :=
  Raw.two (0x280000f9 + 2^17*r.data + 512*r.lo) (0x4060600+r.hi)

def bound (c : Raw.Code) (r : Route) : Bool :=
  decide (ordered r) && r.store < c.size &&
  c[r.left]? == some (low r) && c[r.right]? == some (upper r) &&
  c[r.pack]? == some (join r) && Raw.fst c r.store / 4096 == 0xdc708 &&
  Raw.snd c r.store / 256 == 0x7f00 + r.data &&
  keeps c r.left r.pack r.lo && keeps c r.right r.pack r.hi &&
  keeps c r.pack r.store r.data

-- Interpret a single enabled lane of a dynamic visit. 'convert' stands
-- for the device conversion, without assuming rounding or NaN behavior.
abbrev Regs := Nat → Nat → BitVec 32
abbrev Convert := BitVec 32 → BitVec 16

def Sem (c : Raw.Code) (regs : Regs) (convert : Convert) (r : Route) : Prop :=
  (∀ i v, r.left ≤ i ∨ r.right ≤ i → i < r.store →
      unaffected (Raw.fst c i) v = true → regs (i+1) v = regs i v) ∧
  (c[r.left]? = some (low r) →
      (regs (r.left+1) r.lo).truncate 16 = convert (regs r.left r.x)) ∧
  (c[r.right]? = some (upper r) →
      regs (r.right+1) r.hi = convert (regs r.right r.y) ++ (0 : BitVec 16)) ∧
  (c[r.pack]? = some (join r) →
      regs (r.pack+1) r.data =
        regs r.pack r.hi ||| ((regs r.pack r.lo).truncate 16).zeroExtend 32)

theorem held {c a b v} {regs : Regs} (ok : keeps c a b v = true)
    (ha : a < b) (h : ∀ i, a < i → i < b → unaffected (Raw.fst c i) v = true →
      regs (i+1) v = regs i v) : regs b v = regs (a+1) v := by
  have step (i : Nat) (lt : a < i) (endp : i < b) : regs (i+1) v = regs i v := by
    apply h i lt endp
    have z := List.all_eq_true.mp ok i (List.mem_range.mpr endp)
    simpa [Nat.not_le_of_gt lt] using z
  have aux (n : Nat) (lo : a < n) (hi : n ≤ b) : regs n v = regs (a+1) v := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases eq : a = n
      · rw [eq]
      rw [step n (by omega) (by omega),ih (by omega) (by omega)]
  exact aux b ha (Nat.le_refl b)

def Payload (c : Raw.Code) (r : Route) :=
  Raw.fst c r.store / 4096 = 0xdc708 ∧ Raw.snd c r.store / 256 = 0x7f00 + r.data ∧
  ∀ regs convert, Sem c regs convert r →
    regs r.store r.data = convert (regs r.right r.y) ++ convert (regs r.left r.x)

theorem payload {c r} (ok : bound c r = true) : Payload c r := by
  simp only [bound,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ord,_⟩,left⟩,right⟩,pair⟩,kind⟩,data⟩,a⟩,b⟩,d⟩ := ok
  obtain ⟨hl,hr,_,hp,_⟩ := ord
  refine ⟨kind,data,?_⟩
  rintro regs convert ⟨frame,lo,hi,pack⟩
  have l := held (regs := regs) a hl (fun i h k => frame i _ (.inl (by omega)) (by omega))
  have u := held (regs := regs) b hr (fun i h k => frame i _ (.inr (by omega)) (by omega))
  have z := held (regs := regs) d hp (fun i h k => frame i _ (.inl (by omega)) k)
  rw [z,pack pair,l,u,lo left,hi right]
  rw [BitVec.append_def,BitVec.append_def]
  simp [BitVec.setWidth'_eq]

def payloads (p : Dense.Program) : List (Nat × Nat) :=
  p.toList.filterMap fun r => match r.action with
    | .store _ d _ => if r.pc == 875 then none else some (r.pc,d)
    | _ => none

def Fits (p : Dense.Program) (rs : List Route) :=
  rs.map (fun r => (r.store,r.data)) = payloads p

-- The conversion suffix is straight-line. No branch anywhere else in
-- the function may jump into its interior. Early exit may target halt.
def linear (c : Raw.Code) (rs : List Route) : Bool := Id.run do
  let start := rs.foldl (fun i r => min i (min r.left r.right)) c.size
  let some g := Sync.graph c | return false
  if start ≥ g.size then return false
  for i in [:g.size] do
    match g[i]! with
    | .edge a b =>
      let bypass := fun j => j > start && j+1 != g.size && j != i+1
      if bypass a || bypass b then return false
      if i ≥ start && (a != i+1 || b != i+1) then return false
    | .barrier _ => if i ≥ start then return false
    | .halt => if i ≥ start && i+1 != g.size then return false
  return g[g.size-1]? == some Sync.Node.halt

def Checked (c : Raw.Code) (p : Dense.Program) (rs : List Route) :=
  linear c rs = true ∧ Fits p rs ∧ ∀ r ∈ rs, Payload c r

def accepts (c : Raw.Code) (p : Dense.Program) (rs : List Route) :=
  linear c rs && (rs.map (fun r => (r.store,r.data)) == payloads p) && rs.all (bound c)

theorem certify {c p rs} (ok : accepts c p rs = true) :
    Checked c p rs := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,fun r hr => payload (ok.2 r hr)⟩

-- Public records have no vendor text or words. Expose the matching
-- words and no-clobber obligation as an explicit hypothesis.
def Projected (p : Dense.Program) (rs : List Route) :=
  Fits p rs ∧ (∀ r ∈ rs, ordered r) ∧
    ∀ c : Raw.Code, linear c rs = true → (∀ r ∈ rs, bound c r = true) → Checked c p rs

def valid (p : Dense.Program) (rs : List Route) :=
  (rs.map (fun r => (r.store,r.data)) == payloads p) && rs.all fun r => decide (ordered r)

theorem projected {p rs} (h : valid p rs = true) : Projected p rs := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1,h.2,fun c segment mem => ⟨segment,h.1,fun r hr => payload (mem r hr)⟩⟩

end Hcu.Attention.Pack
