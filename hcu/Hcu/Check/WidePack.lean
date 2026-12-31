import Hcu.Check.Exec
import Hcu.Check.Pack

namespace Hcu.Attention.WidePack
open Pack Exec

-- One set of sixteen stores at offsets 0,16,...,240. Two sets
-- can be interleaved in a single straight-line region (dK and dV).
structure Group where
  start : Nat
  first : Nat
  last : Nat
  addr : Nat
  routes : Array Route

inductive Arrive (g : Sync.Graph) : Nat → List Nat → Prop
  | start : Arrive g 0 []
  | next {i j n xs} (prior : Arrive g i xs) (node : g[i]? = some n)
      (edge : Edges n j) : Arrive g j (i::xs)

def linearIn (g : Sync.Graph) (lo hi : Nat) :=
  (List.range g.size).all fun i =>
    Targets (fun j => decide (j ≤ lo ∨ hi < j ∨ j = i+1)) g[i]!

theorem visit {g lo hi} (ok : linearIn g lo hi = true) {j xs} (p : Arrive g j xs)
    (endp : j ≤ hi) : ∀ i, lo ≤ i → i < j → i ∈ xs := by
  simp only [linearIn,List.all_eq_true,List.mem_range] at ok
  induction p with
  | start => intro i _ lt; omega
  | @next i j n xs prior node edge ih =>
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have good := ok i lt
    rw [getElem!_pos g i lt,eq] at good
    have step : j ≤ lo ∨ hi < j ∨ j = i+1 := by
      cases n with
      | halt => contradiction
      | barrier k => change j = k at edge; subst j; exact of_decide_eq_true good
      | edge k m =>
        change j = k ∨ j = m at edge
        simp only [Targets,Bool.and_eq_true,decide_eq_true_eq] at good
        rcases edge with rfl|rfl
        · exact good.1
        · exact good.2
    intro a h h'
    rw [List.mem_cons]
    by_cases same : a = i
    · exact .inl same
    · exact .inr (ih (by omega) a h (by omega))

def stable (c : Raw.Code) (first pc v : Nat) :=
  keeps c (first-1) pc v

def Unchanged (c : Raw.Code) (first pc v : Nat) :=
  ∀ regs : Regs, (∀ i, first ≤ i → i < pc → unaffected (Raw.fst c i) v = true →
    regs (i+1) v = regs i v) → regs pc v = regs first v

theorem stableAddr {c a b v} (h : stable c a b v = true) (pos : 0 < a) (lt : a ≤ b) :
    Unchanged c a b v := by
  intro regs hr
  have u := held (c:=c) (a:=a-1) (b:=b) (v:=v) (regs:=regs) h (by omega)
    (fun i p => hr i (by omega))
  simpa only [Nat.sub_add_cancel pos] using u

def row (c : Raw.Code) (b : Group) (k : Nat) (r : Route) :=
  bound c r &&
  decide (b.start ≤ r.left ∧ b.start ≤ r.right ∧ b.first ≤ r.store ∧ r.store ≤ b.last) &&
  c[r.store]? == some (Raw.two (0xdc708000+16*k) (0x7f0000+256*r.data+b.addr)) &&
  stable c b.first r.store b.addr && stable c b.first r.store (b.addr+1)

def valid (c : Raw.Code) (g : Sync.Graph) (b : Group) :=
  decide (b.routes.size = 16 ∧ 0 < b.first ∧ b.addr < 255) &&
  linearIn g b.start b.last &&
  (List.range 16).all fun k => b.routes[k]?.any (row c b k)

def Correct (c : Raw.Code) (g : Sync.Graph) (b : Group) :=
  b.routes.size = 16 ∧ ∀ k, k < 16 → ∃ r, b.routes[k]? = some r ∧ Payload c r ∧
    c[r.store]? = some (Raw.two (0xdc708000+16*k) (0x7f0000+256*r.data+b.addr)) ∧
    Unchanged c b.first r.store b.addr ∧ Unchanged c b.first r.store (b.addr+1) ∧
    ∀ xs, Arrive g r.store xs → r.left ∈ xs ∧ r.right ∈ xs ∧ r.pack ∈ xs

theorem correct {c g b} (ok : valid c g b = true) : Correct c g b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨ok.1.1.1,?_⟩
  intro k hk
  have test := ok.2 k hk
  obtain ⟨r,hr,h⟩ : ∃ r, b.routes[k]? = some r ∧ row c b k r = true := by
    cases he : b.routes[k]? with
    | none => simp [he] at test
    | some r => exact ⟨r,rfl,by simpa [he] using test⟩
  simp only [row,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨bound',⟨hl,hu,hp,he⟩⟩,word⟩,sa⟩,sb⟩ := h
  refine ⟨r,hr,payload bound',word,stableAddr sa ok.1.1.2.1 hp,stableAddr sb ok.1.1.2.1 hp,?_⟩
  intro xs path
  have prev := visit ok.1.2 path he
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at bound'
  have ord := bound'.1.1.1.1.1.1.1.1.1
  unfold ordered at ord
  exact ⟨prev _ hl (by omega),prev _ hu (by omega),prev _ (by omega) (by omega)⟩

-- Extra forward sites are FP32 statistics or the out-of-scope zero
-- path. The dwordx4 zero-fill sites are not BF16 pair stores.
def sites (c : Raw.Code) : List Nat :=
  (List.range c.size).filter fun i =>
    Raw.fst c i / 4096 == 0xdc708 &&
    !(c.size == 1872 && [1635,1858,1870].contains i)

def inventory (bs : List Group) :=
  bs.flatMap fun b => b.routes.toList.map Route.store

def check (c : Raw.Code) (bs : List Group) : Bool :=
  let n := if c.size == 1872 then 1 else 4
  [1872,3806,3935].contains c.size && bs.length == n &&
  (inventory bs).mergeSort == sites c &&
  (Sync.graph c).any fun g => bs.all (valid c g)

def Checked (c : Raw.Code) (bs : List Group) :=
  (inventory bs).mergeSort = sites c ∧
  ∃ g, Sync.graph c = some g ∧ ∀ b ∈ bs, Correct c g b

theorem certify {c bs} (ok : check c bs = true) : Checked c bs := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.2,?_⟩
  cases hg : Sync.graph c with
  | none => simp [hg] at ok
  | some g =>
    have all : bs.all (valid c g) = true := by simpa [hg] using ok.2
    exact ⟨g,rfl,fun b hb => correct (List.all_eq_true.mp all b hb)⟩

-- For a row whose four lanes supply bases B, B+4, B+8, B+12,
-- every BF16 column has exactly one store and halfword.
def offset (lane k half : Nat) := 4*lane+16*k+2*half

theorem unique {j : Nat} (h : j < 128) :
    let lane := j/2%4
    let k := j/8
    let half := j%2
    lane < 4 ∧ k < 16 ∧ half < 2 ∧ offset lane k half = 2*j ∧
    ∀ a b d, a < 4 → b < 16 → d < 2 → offset a b d = 2*j →
      a = lane ∧ b = k ∧ d = half := by
  simp only [offset]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro a b d ha hb hd eq
  omega

-- Four independent edits per store. Change the low source, high
-- source, OR input and store offset without changing the row widths.
def rejects (c : Raw.Code) (bs : List Group) :=
  bs.all fun b => (List.range b.routes.size).all fun k =>
    let r := b.routes[k]!
    let edit := fun i x => c.set! i (c[i]! ^^^ x)
    !bound (edit r.left 1) r && !bound (edit r.right Raw.radix) r &&
    !bound (edit r.pack 512) r && !row (edit r.store 16) b k r

end Hcu.Attention.WidePack
