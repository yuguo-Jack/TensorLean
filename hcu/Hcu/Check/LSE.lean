import Hcu.Check.StoreJoin

namespace Hcu.Attention.LSE
open Output

-- The save at 855 selects the first quarter of every wave and
-- tests signed (128 - tile) > v43. Neither x=0 nor x=1 has a tail.
def Active (x t : Nat) :=
  x < 2 ∧ t < 256 ∧ (t &&& 48) = 0 ∧ Placement.row false t < 128-64*x

def position (x t : Nat) := 64*x + Placement.row false t
def owner (r : Nat) := 64*(r%64/16)+r%16

theorem mask (t : Nat) (ht : t < 256) : (t &&& 48) = 0 ↔ t%64 < 16 := by
  suffices ∀ i : Fin 256, (i.val &&& 48) = 0 ↔ i.val%64 < 16 from this ⟨t,ht⟩
  decide +kernel

theorem layout (t : Nat) (ht : t < 256) :
    Placement.row false t = 16*(t/64)+t%16 := (Placement.layout false ⟨_,ht⟩).1

theorem writers (x wave l : Nat) (hx : x < 2) (hw : wave < 4) (hl : l < 64) :
    Active x (64*wave+l) ↔ l < 16 := by
  have ht : 64*wave+l < 256 := by omega
  unfold Active
  rw [mask _ ht,layout _ ht]
  omega

theorem onto (r : Nat) (h : r < 128) :
    Active (r/64) (owner r) ∧ position (r/64) (owner r) = r := by
  have ht : owner r < 256 := by unfold owner; omega
  unfold Active position
  rw [mask _ ht, layout _ ht]
  unfold owner
  omega

theorem only {x t : Nat} (h : Active x t) :
    position x t < 128 ∧ position x t / 64 = x ∧ owner (position x t) = t := by
  obtain ⟨hx,ht,m,_⟩ := h
  rw [mask _ ht] at m
  unfold owner position
  rw [layout _ ht]
  omega

-- Consecutive data dependencies in the scalar and vector carry pairs.
def address (base h x t : Nat) :=
  let a := addPair base 0
  let b := addPair a (4*(128*h))
  let c := addPair b (4*(64*x))
  addPair c (4*Placement.row false t)

theorem exact {base h x t : Nat} (ok : Active x t) (hh : h < 2)
    (mem : base+1024 ≤ 2^64) :
    address base h x t = base+512*h+4*position x t ∧
    address base h x t + 4 ≤ base+1024 := by
  have a := (only ok).1
  unfold position at a ⊢
  unfold address
  dsimp only
  rw [addPair_spec base 0 (by omega),addPair_spec _ (4*(128*h)) (by omega),
    addPair_spec _ (4*(64*x)) (by omega),addPair_spec _ _ (by omega)]
  omega

theorem unique {base h h' x x' t t' : Nat} (a : Active x t) (b : Active x' t')
    (hh : h < 2) (hh' : h' < 2) (mem : base+1024 ≤ 2^64)
    (same : address base h x t = address base h' x' t') : h = h' ∧ x = x' ∧ t = t' := by
  rw [(exact a hh mem).1,(exact b hh' mem).1] at same
  obtain ⟨u,v,w⟩ := only a
  obtain ⟨u',v',w'⟩ := only b
  have eq : position x t = position x' t' := by omega
  rw [eq] at w
  exact ⟨by omega,by omega,w.symm.trans w'⟩

def Written (base head ptr : Nat) :=
  ∃ x t, Active x t ∧ address base head x t = ptr ∧ ptr+4 ≤ base+1024 ∧
    ∀ h' x' t', h' < 2 → Active x' t' → address base h' x' t' = ptr →
      h' = head ∧ x' = x ∧ t' = t

theorem covered {base h r : Nat} (hr : r < 128) (hh : h < 2)
    (mem : base+1024 ≤ 2^64) : Written base h (base+512*h+4*r) := by
  obtain ⟨active,pos⟩ := onto r hr
  obtain ⟨a,b⟩ := exact active hh mem
  rw [pos] at a
  rw [a] at b
  exact ⟨_,_,active,a,b,fun _ _ _ h' live addr =>
    unique live active h' hh mem (addr.trans a.symm)⟩

-- For every actual LSE load and every word in it recover the unique
-- producer. Delta is a different buffer and has a separate producer.
def Consumes (k : Nat) (s : Fetch.State) :=
  ∀ (base : Fetch.Port → Nat), base .lse + 1024 ≤ 2^64 →
    ∀ h t n, h < 2 → t < 256 → n < Fetch.statCount k → Fetch.statPort k n = .lse →
    ∀ i, i < (if k == 1 then 4 else 1) →
    ∃ ptr, s.stats[n]?.bind (fun e => Fetch.address base e h 0 t) = some ptr ∧
      Written (base .lse) h (ptr+4*i) ∧
      ptr+4*i = base .lse + 512*h + 4*(Fetch.statRow k n t+i)

theorem consume {k s} (ok : Fetch.Complete k s) : Consumes k s := by
  intro base mem h t n hh ht hn port i hi
  have result := Fetch.statPhysical ok base h t n hh ht hn (port ▸ mem)
  dsimp only at result
  rw [port] at result
  refine ⟨_,result.2.2.2,?_,by omega⟩
  rw [Nat.add_assoc,← Nat.left_distrib]
  exact covered (by have := result.1; omega) hh mem

-- The address interpreter checks every carry and the selected-lane
-- predicate before logging this payload. It cannot log a value at the
-- end of a skipped arm. Use the same entry run for LSE and the matrix.
def Replays (c : Raw.Code) (p : Dense.Program) (k : Nat) :=
  ∀ o, kind o = k → ∀ x, x < (if k == 0 then 2 else 1) →
  ∀ choices, ∃ g t, Sync.graph c = some g ∧
    Entry.run c p g k choices Entry.fuel (Entry.start k x) = some t ∧
    (k = 0 → (875,Entry.Tag.lseValue) ∈ t.log ∧ t.log.countP (fun z => z.1 == 875) = 1) ∧
    Consumes k t.fetch

theorem replay {c p k rs ev} (ok : StoreJoin.Checked c p k rs ev) : Replays c p k := by
  intro o ho x hx choices
  subst k
  let r := 64*x
  have hr : r < 128 := by unfold r; split at hx <;> omega
  obtain ⟨g,_,_,_,_,_,graph,_,_,_,_,_,_,reach,_⟩ :=
    ok.2.2.2.2 o rfl r 0 0 hr (by decide) (by decide) choices (fun _ => false)
  obtain ⟨t,run,_,_,_,_,_,fetch,log⟩ := reach
  have pos : (canonical o r 0 0).x = x := by
    unfold r
    cases o <;> simp [kind,canonical] at hx ⊢ <;> omega
  rw [pos] at run
  exact ⟨g,t,graph,run,log,consume fetch⟩

def Linked (f : Raw.Code) (p : Dense.Program) (v : Raw.Code) (a : Dense.Program)
    (q : Raw.Code) (b : Dense.Program) :=
  Replays f p 0 ∧ Replays v a 1 ∧ Replays q b 2 ∧
    (∀ x w l, x < 2 → w < 4 → l < 64 → (Active x (64*w+l) ↔ l < 16)) ∧
    (∀ base h r, r < 128 → h < 2 → base+1024 ≤ 2^64 →
      Written base h (base+512*h+4*r))

theorem link {f p v a q b rf ef rv ev rq eqn}
    (fw : StoreJoin.Checked f p 0 rf ef)
    (kv : StoreJoin.Checked v a 1 rv ev)
    (dq : StoreJoin.Checked q b 2 rq eqn) :
    Linked f p v a q b :=
  ⟨replay fw,replay kv,replay dq,writers,fun _ _ _ => covered⟩

end Hcu.Attention.LSE
