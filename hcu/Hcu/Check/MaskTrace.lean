import Hcu.Check.StoreMask

namespace Hcu.Attention.MaskTrace
open Raw WidePack CausalPath StoreValue CausalFlow

-- A scheduled wave supplies 64 lane histories. Read the hardware
-- branch condition from that wave, with no expected row formula.
abbrev Lanes := Nat → Hist → Bool
def anyLane (on : Lanes) (xs : Hist) := (List.range 64).any fun r => on r xs

def scalar (c : Code) (k : Kind) (x i j : Nat) :=
  (branches k).all fun d =>
    i != d.1 || (CausalChoice.taken c k x d.1).any fun b => j == (if b then d.2.2.1 else i+1)

def Jump (c : Code) (g : Sync.Graph) (k : Kind) (x w i j : Nat) (xs : Hist) (on : Lanes) :=
  ∀ a, a < groups k → i = gate k a →
    (∀ r, r < 64 → MaskOperands.Inputs c g k x (64*w+r) xs (on r)) ∧
    ∃ target, g[i]? = some (.edge (i+1) target) ∧
      j = if anyLane on xs then i+1 else target

inductive Run (c : Code) (g : Sync.Graph) (k : Kind) (x w : Nat) (on : Lanes) :
    Nat → Nat → Hist → Prop
  | start : Run c g k x w on 0 0 []
  | next {t i j xs n} (pre : Run c g k x w on t i xs) (node : g[i]? = some n)
      (edge : Exec.Edges n j) (choice : (scalar c k x i j && side k x w i j) = true) (test : Jump c g k x w i j xs on)
      (counter : CausalK.keep k x t i j = true) :
      Run c g k x w on (CausalK.tick k t i) j (i::xs)

variable {c : Code} {k : Kind} {g : Sync.Graph} {bs : List Group}
  {x w i j t a : Nat} {xs : Hist} {on : Lanes}

theorem row (k : Kind) (a x r : Nat) :
    MaskOperands.logical k a x r = baseRow k a x + CausalTail.row r := by
  cases k <;> rfl

theorem value (masks : MaskOperands.Exact c k) (hg : Sync.graph c = some g)
    (hx : x < bound k) (hw : w < 4) (ha : a < groups k)
    (visit : Arrive g (gate k a) xs)
    (inp : ∀ r, r < 64 → MaskOperands.Inputs c g k x (64*w+r) xs (on r)) :
    anyLane on xs = CausalChoice.maskOpen k a x w := by
  have small : x < MaskOperands.width k := by cases k <;> exact hx
  apply Bool.eq_iff_iff.mpr
  simp only [anyLane,CausalChoice.maskOpen,List.any_eq_true,List.mem_range]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  rw [masks g hg a x _ _ _ ha small (by omega : 64*w+r < 256) visit (inp r hr),row]

theorem projects (masks : MaskOperands.Exact c k)
    (sites : CausalPath.Certified c k bs) (ok : CausalChoice.agrees c k)
    (hg : Sync.graph c = some g) (hx : x < bound k) (hw : w < 4)
    (run : Run c g k x w on t i xs) : CausalK.Trace g k x w t i xs := by
  obtain ⟨g',hg',_,_,arms⟩ := sites
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  induction run with
  | start => exact .start
  | @next t i j ys n _ node edge cond test count ih =>
    refine .next ih node edge ?_ count
    rw [← CausalChoice.projects ok hx]
    refine Bool.and_eq_true _ _ |>.mpr ⟨cond,List.all_eq_true.mpr ?_⟩
    intro a mem
    by_cases eq : i = gate k a
    · subst i
      have ha := List.mem_range.mp mem
      obtain ⟨input,target,branch,chosen⟩ := test a ha rfl
      obtain ⟨_,_,_,dest,_⟩ := arms a ha
      have same := value masks hg hx hw ha (arrive (CausalK.base ih)) input
      rw [dest] at branch
      cases branch
      rw [same] at chosen
      exact Bool.or_eq_true _ _ |>.mpr (.inr (beq_iff_eq.mpr chosen))
    · simp [eq]

#print axioms projects

def Certified (c : Code) (k : Kind) (bs : List Group) :=
  ∀ g, Sync.graph c = some g → ∀ x w on t i xs, x < bound k → w < 4 →
    Run c g k x w on t i xs →
    CausalK.Trace g k x w t i xs ∧
    (g[i]? = some .halt → ∀ a, a < groups k → ∃ b : Group, bs[a]? = some b ∧
      ∀ (slot : Nat) (r : Pack.Route), b.routes[slot]? = some r →
        xs.count r.store = (CausalChoice.maskOpen k a x w).toNat)

theorem certify (masks : MaskOperands.Exact c k)
    (sites : CausalPath.Certified c k bs) (choices : CausalChoice.Certified c k bs) :
    Certified c k bs := by
  intro g hg x w on t i xs hx hw run
  have tr := projects masks sites choices.1 hg hx hw run
  refine ⟨tr,?_⟩
  intro done a ha
  obtain ⟨agree,_,g',hg',_,_,count⟩ := choices
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  have real := (CausalChoice.walk agree hx _ _ _ _).mpr (CausalK.base tr)
  obtain ⟨b,lookup,_,hit⟩ := (count x w i xs hx real done).2 a ha
  exact ⟨b,lookup,hit⟩

#print axioms certify

-- The unchanged EXECZ instruction would issue a store region that
-- used to be skipped. This is an isolated offline edit to the two ORs.
def Changed (c : Code) :=
  ∀ g, Sync.graph c = some g → ∀ xs j j' before after, Arrive g 3616 xs →
    Jump c g .dq 0 0 3616 j xs before →
    Jump (MaskOperands.erased c) g .dq 0 0 3616 j' xs after →
    j = 3722 ∧ j' = 3617

theorem changed (sites : CausalPath.Certified c .dq bs)
    (masks : MaskOperands.Exact c .dq) (diff : MaskOperands.Difference c) :
    Changed c := by
  intro g hg ys pc pc' before after arr orig edit
  obtain ⟨g',hg',_,_,arms⟩ := sites
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  obtain ⟨_,_,_,node,_⟩ := arms 3 (by decide)
  change g'[3616]? = some (.edge 3617 3722) at node
  obtain ⟨a,target,prev,x⟩ := orig 3 (by decide) rfl
  obtain ⟨b,target',post,y⟩ := edit 3 (by decide) rfl
  rw [node] at prev post
  cases prev
  cases post
  have closed : anyLane before ys = false := by
    have condition := value (a:=3) masks hg (by decide : 0 < bound .dq) (by decide : 0 < 4)
      (by decide) arr a
    exact condition
  have flips := diff.2.2.2.2 _ hg 3 0 ys (by decide) (by decide) arr _ _
    (a 0 (by decide)) (b 0 (by decide))
  have opened : anyLane after ys = true :=
    List.any_eq_true.mpr ⟨0,List.mem_range.mpr (by decide),(flips.2 (flips.1.mpr (by decide))).2.1⟩
  rw [closed] at x
  rw [opened] at y
  exact ⟨x,y⟩

#print axioms changed
end Hcu.Attention.MaskTrace
