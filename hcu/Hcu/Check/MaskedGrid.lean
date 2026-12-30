import Hcu.Check.MaskedLoop

/-! A compressed launch trace. Python must first establish that the actual
    address and value flow of every store agrees with its logical tile.
    Lean checks grid coverage and the exact reference result of this IR. -/
namespace Hcu.Masked.Grid

structure Shape where
  m : Nat
  panels : Nat
  depth : Nat
  left : Nat
  right : Nat
  grid : Nat

abbrev Tile := Nat × Nat × Nat × Nat × Nat

def valid (s : Shape) (e : Nat) := if e = 0 then s.left else s.right

def index (s : Shape) (e r c : Nat) :=
  ((if e = 0 then 0 else (s.left+63)/64) + r) * s.panels + c

def job (s : Shape) (e r c : Nat) : Tile :=
  let t := index s e r c
  (e,r,c,t%s.grid,t/s.grid)

def count (ts : List Tile) (e r c : Nat) :=
  (ts.filter fun x => x.1 == e && x.2.1 == r && x.2.2.1 == c).length

def scheduled (s : Shape) (e r : Nat) : Bool := r < (valid s e+63)/64

def gridOK (s : Shape) (ts : List Tile) : Bool :=
  s.grid > 0 && s.panels > 0 && s.depth > 0 && 128*s.depth < 2^31 &&
  s.left ≤ s.m && s.right ≤ s.m &&
  ts.all (fun x =>
    let (e,r,c,_,_) := x
    e < 2 && scheduled s e r && c < s.panels && x == job s e r c) &&
  (List.range 2).all fun e =>
    (List.range ((s.m+63)/64)).all fun r =>
    (List.range s.panels).all fun c =>
      count ts e r c == (if scheduled s e r then 1 else 0)

theorem coverage {s : Shape} {ts : List Tile} (ok : gridOK s ts = true)
    (e i j : Nat) (he : e < 2) (hi : i < s.m) (hj : j < 256*s.panels) :
    count ts e (i/64) (j/256) = (if scheduled s e (i/64) then 1 else 0) ∧
    valid s e ≤ s.m := by
  simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at ok
  refine ⟨ok.2 e he (i/64) (by omega) (j/256) (by omega),?_⟩
  unfold valid
  split <;> omega

theorem placement {s : Shape} {ts : List Tile} (ok : gridOK s ts = true)
    (e r c b t : Nat) (mem : (e,r,c,b,t) ∈ ts) :
    e < 2 ∧ scheduled s e r = true ∧ c < s.panels ∧ b < s.grid ∧
    b + s.grid*t = index s e r c ∧
    ∀ b' t', b' < s.grid → b' + s.grid*t' = index s e r c → b'=b ∧ t'=t := by
  simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have h := ok.1.2 (e,r,c,b,t) mem
  simp only [job, beq_iff_eq,
    Prod.mk.injEq, true_and] at h
  obtain ⟨⟨⟨he,hr⟩,hc⟩,hb,ht⟩ := h
  have hg : 0 < s.grid := by omega
  subst b t
  refine ⟨he,hr,hc,Nat.mod_lt _ hg,Nat.mod_add_div _ _,?_⟩
  intro i j bound eq
  rw [← eq,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound,
    Nat.add_mul_div_left _ _ hg,Nat.div_eq_of_lt bound,Nat.zero_add]
  exact ⟨rfl,rfl⟩

structure Inputs where
  a : Nat → Nat → Nat → Int
  b : Nat → Nat → Nat → Int
  old : Nat → Nat → Nat → Int

def term (x : Inputs) (e i j k : Nat) := x.a e i k * x.b e j k

def run (s : Shape) (ts : List Tile) (x : Inputs) (e i j : Nat) : Int :=
  if count ts e (i/64) (j/256) = 0 then x.old e i j
  else if i < valid s e then Loop.accumulate (term x e i j) 0 s.depth else 0

def reference (s : Shape) (x : Inputs) (e i j : Nat) : Int :=
  match classify s.m (valid s e) i with
  | .untouched => x.old e i j
  | .zero => 0
  | .dot => ((List.range (128*s.depth)).map (term x e i j)).sum

theorem correct {s : Shape} {ts : List Tile} (ok : gridOK s ts = true)
    (x : Inputs) (e i j : Nat) (he : e < 2) (hi : i < s.m) (hj : j < 256*s.panels) :
    run s ts x e i j = reference s x e i j := by
  obtain ⟨h,_⟩ := coverage ok e i j he hi hj
  unfold run reference classify
  rw [h, Loop.prefixSum, Int.zero_add]
  simp only [scheduled, decide_eq_true_eq]
  by_cases active : i/64 < (valid s e+63)/64
  · rw [ite_eq_left active, ite_eq_right (by omega : ¬ (i ≥ s.m ∨ i/64 ≥ (valid s e+63)/64))]
    by_cases inside : i < valid s e <;> simp [inside]
  · rw [ite_eq_right active, ite_eq_left (by omega : i ≥ s.m ∨ i/64 ≥ (valid s e+63)/64)]
    rfl

-- v_bfe_u32 extracts the low bit of the retained half. The hardware
-- uses a 32-bit add followed by a shift. Exclude NaNs and infinities.
def epilogue (word : Nat) := ((word + (word/65536)%2 + 32767) % 2^32) / 65536

def nearestEven (word : Nat) := word/65536 +
  if word%65536 > 32768 ∨ (word%65536 = 32768 ∧ (word/65536)%2 = 1) then 1 else 0

theorem epilogue_ok (word : Nat) (finite : word < 0xff800000) :
    epilogue word = nearestEven word := by
  unfold epilogue nearestEven
  rw [Nat.mod_eq_of_lt (by omega : word + (word/65536)%2 + 32767 < 2^32)]
  split <;> omega

def Valid (s : Shape) (ts : List Tile) : Prop :=
  gridOK s ts = true ∧
  (∀ word, word < 0xff800000 → epilogue word = nearestEven word) ∧
  (∀ e r c b t, (e,r,c,b,t) ∈ ts →
    e < 2 ∧ scheduled s e r = true ∧ c < s.panels ∧ b < s.grid ∧
    b + s.grid*t = index s e r c ∧
    ∀ b' t', b' < s.grid → b' + s.grid*t' = index s e r c → b'=b ∧ t'=t) ∧
  (∀ x e i j, e < 2 → i < s.m → j < 256*s.panels →
    run s ts x e i j = reference s x e i j) ∧
  ∀ r c, r < 64 → c < 256 →
    ∃ w m p l a, w < 4 ∧ m < 4 ∧ p < 2 ∧ l < 64 ∧ a < 8 ∧ dst w m p l a = (r,c) ∧
      ∀ v i j d f, v < 4 → i < 4 → j < 2 → d < 64 → f < 8 →
        dst v i j d f = (r,c) → (v,i,j,d,f) = (w,m,p,l,a)

theorem certify {s : Shape} {ts : List Tile} (ok : gridOK s ts = true) : Valid s ts :=
  ⟨ok,epilogue_ok,placement ok,correct ok,fun _ _ hr hc => owner hr hc⟩

end Hcu.Masked.Grid
