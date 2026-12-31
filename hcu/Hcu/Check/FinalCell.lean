import Hcu.Check.StoreCell

namespace Hcu.Attention.FinalCell
open Raw CausalSource CausalFlow Accumulator WidePack DynamicChain StoreValue StoreCell
open CausalGrid (Write Stores Hits SameThread)

variable {c : Code} {g : Sync.Graph} {l : Reconverge.Labels} {mode : View}
  {qs : List Chain} {fs : List Flow} {bs : List Group} {q v : Bool}
  {w u : Write} {base h i j pc stop t : Nat} {xs x gap : Hist}

-- A static site may occur multiple times. Keep the exact reverse
-- prefix identifying the registers at the selected dynamic visit.
open Classical in
noncomputable def latest (hit : Nat → Prop) : Hist → Option (Nat × Hist)
  | [] => none
  | a :: rest => if hit a then some (a,rest) else latest hit rest

theorem select {hit : Nat → Prop} (yes : hit pc) (miss : ∀ j ∈ gap, ¬hit j) :
    latest hit (gap ++ pc :: x) = some (pc,x) := by
  induction gap with
  | nil => simp [latest,yes]
  | cons j tail ih =>
    simp only [List.cons_append,latest,ite_eq_right (miss j (.head _))]
    exact ih fun k hk => miss k (List.mem_cons_of_mem _ hk)

def target (bs : List Group) (q v : Bool) (base h i j pc : Nat) :=
  ∃ w, Hits q v base h i j w ∧ Stores bs w pc

theorem samePC {a b} (h : Stores bs w a) (k : Stores bs w b) : a = b := by
  obtain ⟨s,r,hs,hr,rfl⟩ := h
  obtain ⟨s',r',hs',hr',rfl⟩ := k
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  rfl

-- A write from the earlier arm cannot appear in the part of the
-- history strictly after the later store. No timestamp order is assumed.
theorem earlier {a b : Nat}
    (sep : CausalGrid.NoReturn g bs)
    (first : Stores bs u a) (last : Stores bs w b)
    (lo : u.alt = false) (hi : w.alt = true)
    (tr : CausalK.Trace g (CausalPath.grad q) w.x (w.tid/64) t stop xs)
    (cut : xs = gap ++ b :: x) : a ∉ gap := by
  intro h
  obtain ⟨p,r,eq⟩ := List.append_of_mem h
  have both : xs = p ++ a :: (r ++ b :: x) := by rw [cut,eq,List.append_assoc]; rfl
  obtain ⟨_,pre⟩ := StoreCell.past tr both
  exact sep _ _ _ _ _ first last lo hi (CausalPath.arrive (CausalK.base pre)) (by simp)

theorem noLater
    (sep : CausalGrid.NoReturn g bs)
    (chosen : Hits q v base h i j w)
    (final : ∀ u, Hits q v base h i j u →
      SameThread u w ∧ (u = w ∨ u.alt.toNat < w.alt.toNat))
    (store : Stores bs w pc)
    (tr : CausalK.Trace g (CausalPath.grad q) w.x (w.tid/64) t stop xs)
    (cut : xs = gap ++ pc :: x)
    (count : xs.count pc = 1) :
    latest (target bs q v base h i j) xs = some (pc,x) ∧
      ∀ k ∈ gap, ¬ target bs q v base h i j k := by
  have free : pc ∉ gap := by
    rw [cut,List.count_append,List.count_cons_self] at count
    exact fun hit => by have := List.count_pos_iff.mpr hit; omega
  have skip : ∀ k ∈ gap, ¬ target bs q v base h i j k := by
    rintro k hk ⟨other,hit,old⟩
    rcases (final other hit).2 with rfl|ord
    · exact free ((samePC old store) ▸ hk)
    have bits : other.alt = false ∧ w.alt = true := by
      cases a : other.alt <;> cases b : w.alt <;> simp [a,b] at ord ⊢
    exact earlier sep old store bits.1 bits.2 tr cut hk
  exact ⟨cut.symm ▸ select ⟨_,chosen,store⟩ skip,skip⟩


-- Replay stores for a single output cell. Sites are classified by the
-- proved address map. Payloads come from the encoded store source at
-- that exact visit. Histories are newest first.
noncomputable def read (c : Code) (hit : Nat → Prop) (values : Wave Word)
    (lane b : Nat) (log : Hist) : Option (BitVec 16) := do
  let (p,pre) ← latest hit log
  let reg := Raw.snd c p / 256 - 0x7f00
  return halfword (values lane pre reg 2) b

def Result (c : Code) (g : Sync.Graph) (l : Reconverge.Labels) (qs : List Chain)
    (fs : List Flow) (hit : Nat → Prop) (r : Pack.Route) (lane b : Nat) (log pre : Hist) :=
  ∃ es, Formula c true g l qs fs r.store pre (port r b) es ∧
    ∀ values a o mac z active conv, Local c true g l values a o mac z →
      Live c g values a o lane active → active pre = true →
      Pack.Sem c (regs values lane r.store pre) conv r →
      read c hit values lane b log =
        some (conv (readValue c values a o mac z lane r.store pre (port r b) es))

theorem value {r : Pack.Route} {lane b hit}
    (which : latest hit xs = some (r.store,x))
    (pay : Pack.Payload c r)
    (atStore : AtVisit c g l qs fs r lane b x) : Result c g l qs fs hit r lane b xs x := by
  obtain ⟨es,form,eval⟩ := atStore
  refine ⟨es,form,?_⟩
  intro values a o mac z active conv localOK live enabled cast
  simp only [read,which,Option.bind_eq_bind,Option.bind_some,pay.2.1,
    Nat.add_sub_cancel_left,Option.pure_def,eval _ _ _ _ _ _ _ localOK live enabled cast]

def Overlap (bs : List Group) (q v : Bool) (base h i j : Nat) (xs x : Hist) :=
  CausalGrid.middle q i →
    ∃ k, Hits q v base h i j (CausalGrid.owner q v h i j) ∧
      Stores bs (CausalGrid.owner q v h i j) k ∧ xs.count k = 1 ∧ k ∈ x

theorem overlap
    (path : CausalPath.Certified c (CausalPath.grad q) bs)
    (arms : CausalGrad.Certified c q bs)
    (grid : CausalGrid.Binding c bs q) (hg : Sync.graph c = some g)
    (mem : base + 66048 ≤ 2^64) (hh : h < 2) (hi : i < 129) (hj : j < 128)
    (last : w = CausalGrid.last q v h i j)
    (store : Stores bs w pc)
    (sep : CausalGrid.NoReturn g bs)
    (tr : CausalK.Trace g (CausalPath.grad q) w.x (w.tid/64) t stop xs)
    (done : g[stop]? = some .halt) (cut : xs = gap ++ pc :: x) :
    Overlap bs q v base h i j xs x := by
  intro mid
  let old := CausalGrid.owner q v h i j
  have active : CausalGrid.Active q v old := (CausalGrid.chosen q v hh hi hj).1
  have first : old.alt = false := by
    have small := mid.2.2
    simp [old,CausalGrid.owner,show ¬128 ≤ i by omega]
  have other : w = {old with alt := true} := by
    have cond : (!q && 64 ≤ i && i < 128) = true := by
      obtain ⟨rfl,lo,up⟩ := mid
      simp [lo,up]
    rw [last,CausalGrid.last,ite_eq_left cond]
  have later : w.alt = true := by rw [other]
  obtain ⟨_,_,b,r,_,_,hb,hr,_⟩ := grid v old base active mem
  have earlierSite : Stores bs old r.store := ⟨b,r,hb,hr,rfl⟩
  have skip := earlier sep earlierSite store first later tr cut
  have walk := CausalK.base tr
  rw [other] at walk
  have one := CausalPath.gradient path active earlierSite hg walk done
  refine ⟨_,(CausalGrid.exactly q v _ hh hi hj).mpr (.inl rfl),earlierSite,one,?_⟩
  have ne : r.store ≠ pc := by
    intro eq
    rw [eq] at earlierSite
    have wrong := (CausalGrid.phase arms store).mp ((CausalGrid.phase arms earlierSite).mpr first)
    simp [later] at wrong
  have a : r.store ∈ xs := List.count_pos_iff.mp (by rw [one]; decide)
  rw [cut,List.mem_append,List.mem_cons] at a
  exact (a.resolve_left skip).resolve_left ne

def Final (c : Code) (l : Reconverge.Labels) (mode : View)
    (qs : List Chain) (fs : List Flow) (bs : List Group) (q : Bool) :=
  ∃ g, Sync.graph c = some g ∧
    ∀ base v h i j, base+66048 ≤ 2^64 → h < 2 → i < 129 → j < 128 →
      let w := CausalGrid.last q v h i j
      let site := target bs q v base h i j
      let kind := CausalPath.grad q
      Hits q v base h i j w ∧
      (∀ other, Hits q v base h i j other → SameThread other w) ∧
      (∃ logs, CausalK.Complete g kind w.x logs ∧
        Rendezvous.Safe (CausalK.batch c logs)) ∧
      ∃ r, Stores bs w r.store ∧ Pack.Payload c r ∧
        ∀ t stop xs, CausalK.Trace g kind w.x (w.tid/64) t stop xs → g[stop]? = some .halt →
          xs.count r.store = 1 ∧ ∃ gap x,
            xs = gap ++ r.store::x ∧ latest site xs = some (r.store,x) ∧
            (∀ k ∈ gap, ¬site k) ∧ Overlap bs q v base h i j xs x ∧
            Result c g l qs fs site r (w.tid%64) (j%2) xs x

theorem certify
    (path : CausalPath.Certified c (CausalPath.grad q) bs)
    (loop : CausalK.Certified c (CausalPath.grad q) bs)
    (arms : CausalGrad.Certified c q bs)
    (grid : CausalGrid.Certified c q bs)
    (checked : StoreValue.Certified c l mode qs fs (allRoutes bs))
    (query : mode = .query → q = true) (ordinary : mode = .ordinary ∨ mode = .query) :
    Final c l mode qs fs bs q := by
  obtain ⟨⟨g,hg,sep,_⟩,_,binding,_,_⟩ := grid
  obtain ⟨_,g',hg',loops⟩ := loop
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨g,hg,?_⟩
  intro base v h i j mem hh hi hj w site kind
  obtain ⟨hit,after⟩ := CausalGrid.latest (base:=base) q v _ (CausalGrid.passClock q v) hh hi hj
  have good : CausalGrid.Active q v w := hit.1
  have hx : w.x < CausalPath.bound kind := by
    have hx := good.1
    change w.x < CausalPath.bound (CausalPath.grad q)
    unfold CausalGrid.width at hx
    cases q <;> exact hx
  obtain ⟨logs,complete,_,safe⟩ := CausalK.extend (loops _ hx).1 (fun _ => [])
    (fun _ => ⟨0,0,.start⟩)
  obtain ⟨_,_,b,r,_,_,hb,hr,_,_,_,pay,_⟩ := binding v w base good mem
  have st : Stores bs w r.store := ⟨b,r,hb,hr,rfl⟩
  have once : CausalK.Once g kind w.x w.tid r.store := by
    intro t m ys tr done
    exact CausalPath.gradient path good st hg (CausalK.base tr) done
  have seen : Issued c g l mode qs fs kind w.x w.tid (j%2) r := by
    refine StoreCell.issue checked hg (StoreCell.member (List.mem_of_getElem? hb) hr) (by omega) ?_ once
    intro modeQ
    unfold kind CausalPath.grad
    rw [query modeQ]
    rfl
  refine ⟨hit,fun other yes => (after other yes).1,⟨logs,complete,safe⟩,r,st,pay,?_⟩
  intro t stop xs tr done
  obtain ⟨num,gap,x,cut,visit⟩ := seen _ _ _ tr done
  obtain ⟨found,noneAfter⟩ := noLater sep hit after st tr cut num
  exact ⟨num,gap,x,cut,found,noneAfter,overlap path arms binding hg mem hh hi hj rfl st sep tr done cut,
    value found pay (visit (by rcases ordinary with rfl|rfl <;> trivial))⟩

#print axioms noLater
#print axioms value
#print axioms certify

end Hcu.Attention.FinalCell
