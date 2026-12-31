import Hcu.Check.Lanes
import Hcu.Check.Pack

namespace Hcu.Attention.StoreJoin
open Output

-- Bind a particular symbolic address, its immediate, the data operand,
-- and the exact store PC in every terminating path. Matching the number
-- of stores or a list of offsets alone would miss swaps of data operands.
def slot (c : Raw.Code) (k : Nat) (rs : List Pack.Route) (allowed : List (List Nat))
    (hs : List Address.Hit) (v j : Nat) :=
  hs.any fun h => rs.any fun r =>
    Placement.version k h.pc h.addr == some v && h.pc == r.store &&
    Raw.snd c h.pc % 256 == h.addr && Raw.fst c h.pc % 4096 == 16*j &&
    (allowed.all fun xs => xs.count h.pc == 1)

def check (c : Raw.Code) (p : Dense.Program) (k : Nat) (rs : List Pack.Route)
    (events : List Dense.Event) (allowed : List (List Nat)) : Bool :=
  match Address.replay c k with
  | none => false
  | some hs =>
    ((Entry.casesFor k).all fun (_,x) => Dense.check p events allowed 512 (Dense.initial x)) &&
    ((List.range (Placement.versions k)).all fun v =>
      (List.range 8).all (slot c k rs allowed hs v))

def address (c : Raw.Code) (h : Address.Hit) (e : Address.Env) (b : Nat) :=
  (Address.eval e h.terms.1 + Raw.radix * Address.eval e h.terms.2 +
    Raw.fst c h.pc % 4096 + 2*b) % 2^64

def Complete (c : Raw.Code) (p : Dense.Program) (k : Nat) (rs : List Pack.Route)
    (events : List Dense.Event) :=
  ∀ o, kind o = k → ∀ row head col, row < 128 → head < 2 → col < 64 →
  let s := canonical o row head col
  ∀ rawChoices denseChoices, ∃ g hs f stores hit r,
    Sync.graph c = some g ∧ Address.replay c k = some hs ∧
    hit ∈ hs ∧ r ∈ rs ∧ hit.pc = r.store ∧
    Placement.version k hit.pc hit.addr = some s.ver ∧ Raw.snd c hit.pc % 256 = hit.addr ∧
    Entry.Reached c p k g o s rawChoices f hit ∧ Lanes.Routed o s row col ∧
    Raw.fst c hit.pc % 4096 = 16*s.j ∧
    Dense.run p denseChoices 512 (Dense.initial s.x) = some (events,stores) ∧
    stores.count hit.pc = 1 ∧ Pack.Payload c r ∧
    ∀ (base : Port → Nat) (other : Nat → Nat), base o + 32768 ≤ 2^64 →
      address c hit (Entry.env f base s other) s.b = base o + lin row head col ∧
      lin row head col + 2 ≤ 32768

theorem port_eq {o s} (legal : Legal o s) : Address.port (kind o) s.ver = o := by
  have active := legal.1
  cases o with
  | out | dq => rfl
  | dk | dv => rcases active.2 with h|h <;> rw [h] <;> decide

theorem certify {c p k rs events allowed} (ok : check c p k rs events allowed = true)
    (entry : Entry.Bound c p k) (pack : Pack.Checked c p rs) :
    Complete c p k rs events := by
  obtain ⟨g,hs,graph,_,replay,_,each⟩ := entry
  simp only [check,replay,Bool.and_eq_true,List.all_eq_true,List.mem_range,slot,
    List.any_eq_true,beq_iff_eq] at ok
  intro o ko row head col hr hh hc s rawChoices denseChoices
  subst k
  obtain ⟨legal,rt,ht,ct⟩ := Output.covers o hr hh hc
  have port := port_eq legal
  have lt : kind o < 3 := by cases o <;> decide
  have a : Legal (Address.port (kind o) s.ver) s := by rw [port]; exact legal
  have d := ok.1 _ (Entry.member lt a)
  obtain ⟨stores,mem,run⟩ := Dense.total d denseChoices
  obtain ⟨hit,m,r,n,⟨⟨⟨⟨ver,pc⟩,addr⟩,imm⟩,once⟩⟩ :=
    ok.2 s.ver (Output.bounds legal).2.1 s.j legal.2.2.2.1
  have known := each hit m s.ver ver s rfl a rawChoices
  rw [port] at known
  obtain ⟨f,reach,actual⟩ := known
  have lane := Lanes.routed legal
  rw [rt,ct] at lane
  refine ⟨g,hs,f,stores,hit,r,graph,replay,m,n,pc,ver,addr,reach,lane,imm,run,
    once stores mem,pack.2.2 r n,?_⟩
  intro base other limit
  obtain ⟨lo,hi⟩ := actual base other limit
  unfold address
  rw [lo,hi,Nat.mod_add_div,imm]
  have out := Output.exact legal limit
  rw [rt,ht,ct] at out
  exact out

def accepts (c : Raw.Code) (p : Dense.Program) (k : Nat) (rs : List Pack.Route)
    (events : List Dense.Event) (allowed : List (List Nat)) :=
  Pack.accepts c p rs && Address.accepts c k && Entry.accepts c p k &&
    check c p k rs events allowed

def Checked (c : Raw.Code) (p : Dense.Program) (k : Nat) (rs : List Pack.Route)
    (events : List Dense.Event) :=
  Pack.Checked c p rs ∧ Address.Bound c k ∧ Entry.Bound c p k ∧ Lanes.aligned ∧ Complete c p k rs events

theorem combined {c p k rs events allowed}
    (ok : accepts c p k rs events allowed = true) : Checked c p k rs events := by
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨packed,addr⟩,entry⟩,joined⟩ := ok
  have e := Entry.certify entry addr
  have r := Pack.certify packed
  exact ⟨r,Address.bound addr,e,Lanes.alignment,certify joined e r⟩

end Hcu.Attention.StoreJoin
