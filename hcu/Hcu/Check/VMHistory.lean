import Hcu.Check.QueueAge
import Hcu.Check.WidePack

namespace Hcu.Attention.VMHistory
open Raw WidePack QueueAge

def threshold (c : Raw.Code) (i : Nat) :=
  let w := fst c i
  if w/65536 == 0xbf8c && w/16384%4 == 0 then w%16 else 16
def globalVM (c : Raw.Code) (i : Nat) :=
  let w := fst c i
  (w/65536 == 0xdc50 || w/65536 == 0xdc5c) && c[i]?.any (· ≥ radix)

def bound (c : Raw.Code) (g : Sync.Graph) (a : QueueAge.Code) :=
  g.size == a.size && g.size == c.size && (List.range g.size).all fun i =>
    a[i]!.vm == threshold c i && (a[i]!.kind == 1) == globalVM c i &&
    Exec.Targets (fun j => a[i]!.next.contains j) g[i]!

def Drained (c : Raw.Code) (gap : List Nat) :=
  ∃ newer i older, gap = newer ++ i::older ∧ threshold c i < 16 ∧
    threshold c i ≤ (older.filter (globalVM c)).length

variable {a : QueueAge.Code} {g : Sync.Graph} {c : Raw.Code} {p i j : Nat}
    {xs ys : List Nat}

theorem edge (ck : bound c g a = true) {n} (atI : g[i]? = some n) (e : Exec.Edges n j) :
    i < a.size ∧ a[i]!.vm = threshold c i ∧ (a[i]!.kind == 1) = globalVM c i ∧
    j ∈ a[i]!.next := by
  simp only [bound,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ck
  obtain ⟨hi,eq⟩ := getElem?_eq_some_iff.mp atI
  obtain ⟨⟨vm,kind⟩,edges⟩ := ck.2 i hi
  refine ⟨ck.1.1 ▸ hi,vm,kind,?_⟩
  rw [getElem!_pos g i hi,eq] at edges
  cases n with
  | halt => contradiction
  | barrier u =>
    change j = u at e
    subst u
    exact List.contains_iff_mem.mp edges
  | edge x y =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp edges
    change j = x ∨ j = y at e
    rcases e with rfl|rfl
    · exact List.contains_iff_mem.mp l
    · exact List.contains_iff_mem.mp r

-- The gap is in reverse execution order. On a backedge the same
-- static PC can occur twice with different numbers of younger reads.
theorem pending (ck : bound c g a = true) (dest : a[p]!.dest ≠ 0) (kind : a[p]!.kind = 1)
    (path : Arrive g i (xs ++ p::ys)) :
    Drained c xs ∨ Live a p i (xs.filter (globalVM c)).length := by
  induction xs generalizing i with
  | nil =>
    cases path with
    | next _ node e =>
      obtain ⟨hp,_,_,adj⟩ := edge ck node e
      exact Or.inr (.issue hp dest adj)
  | cons j xs ih =>
    cases path with
    | next earlier node e =>
      obtain ⟨_,vm,k,adj⟩ := edge ck node e
      rcases ih earlier with ⟨u,b,v,eq,low,h⟩ | live
      · exact Or.inl ⟨j::u,b,v,by simp [eq],low,h⟩
      by_cases drain : threshold c j < 16 ∧ threshold c j ≤ (xs.filter (globalVM c)).length
      · exact Or.inl ⟨[],j,xs,rfl,drain⟩
      have cont := Live.carry live adj (by simpa [limit,kind,vm] using drain)
      right
      have eq : nextAge a[j]! a[p]!.kind (xs.filter (globalVM c)).length =
          ((j::xs).filter (globalVM c)).length := by
        by_cases h : 1 = a[j]!.kind
        · have b : globalVM c j = true := k.symm.trans (beq_iff_eq.mpr h.symm)
          simp [nextAge,kind,h,b]
        · have b : globalVM c j = false := k.symm.trans (beq_eq_false_iff_ne.mpr (Ne.symm h))
          simp [nextAge,kind,h,b]
      exact eq ▸ cont

theorem discharged (ck : bound c g a = true) (safe : Safe a)
    (kind : a[p]!.kind = 1) (hit : a[i]!.refs &&& a[p]!.dest ≠ 0)
    (path : Arrive g i (xs ++ p::ys)) : Drained c xs := by
  have dest : a[p]!.dest ≠ 0 := by intro eq; simp [eq] at hit
  exact (pending ck dest kind path).resolve_right (fun live => hit (safe _ _ _ live).2)

#print axioms discharged
end Hcu.Attention.VMHistory
