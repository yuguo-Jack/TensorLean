import Hcu.Check.Dense

namespace Hcu.Attention.Placement
open Dense

-- For dQ the high row bits come from the wave's first lane, read at
-- entry. The other two functions use each thread's own work-item ID.
def row (dq : Bool) (i : Nat) :=
  let top := if dq then ((i/64*64) >>> 2) &&& 0x3ffffff0 else (i >>> 2) &&& 48
  top ||| (i &&& 15)

def laneByte (i : Nat) := ((i >>> 3) &&& 6) <<< 1

theorem layout (dq : Bool) (t : Fin 256) :
    row dq t = 16*(t.val/64)+t.val%16 ∧ laneByte t = 4*(t.val/16%4) := by
  revert dq t
  decide +kernel

-- A packed dword contains two consecutive BF16 values. j selects one
-- of eight immediate offsets in bytes, b selects the low or high half.
def Hits (dq : Bool) (r c t j b : Nat) :=
  t < 256 ∧ j < 8 ∧ b < 2 ∧ row dq t = r ∧ laneByte t + 16*j + 2*b = 2*c

def owner (r c : Nat) := 64*(r/16) + r%16 + 16*(c/2%4)

theorem hits (dq : Bool) (r c : Nat) (hr : r < 64) (hc : c < 64) :
    Hits dq r c (owner r c) (c/8) (c%2) := by
  have bound : owner r c < 256 := by unfold owner; omega
  obtain ⟨a,b⟩ := layout dq ⟨_,bound⟩
  change row dq (owner r c) = _ at a
  change laneByte (owner r c) = _ at b
  unfold Hits
  rw [a,b]
  simp only [owner]
  omega

theorem unique {dq r c t j b} (h : Hits dq r c t j b) :
    t = owner r c ∧ j = c/8 ∧ b = c%2 := by
  obtain ⟨ht,hj,hb,hr,hc⟩ := h
  obtain ⟨x,y⟩ := layout dq ⟨t,ht⟩
  simp only at x y
  rw [x] at hr
  rw [y] at hc
  unfold owner
  omega

-- Function kinds 0/1/2 = forward, dK/dV and dQ. A version identifies
-- an address register pair over its live interval. Q reuses v[5:6].
def versions : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | _ => 0

def version (kind pc addr : Nat) : Option Nat :=
  match kind,addr with
  | 0,0 => if pc == 875 then none else some 0
  | 1,52 => some 0
  | 1,48 => some 1
  | 1,24 => some 2
  | 1,28 => some 3
  | 2,5 => if pc < 925 then some 0 else some 1
  | _,_ => none

def offset (p : Program) (kind v pc : Nat) : Option Nat := do
  let r ← p.toList.find? (fun r => r.pc == pc)
  let .store addr _ imm := r.action | none
  guard (version kind pc addr == some v)
  return imm

def offsets (p : Program) (kind v : Nat) (stores : List Nat) :=
  stores.filterMap (offset p kind v)

def consecutive (xs : List Nat) := xs = [0,16,32,48,64,80,96,112]

def ready (p : Program) (kind : Nat) (allowed : List (List Nat)) : Bool :=
  kind < 3 && allowed.all fun stores => (List.range (versions kind)).all fun v =>
    offsets p kind v stores == [0,16,32,48,64,80,96,112]

def Located (dq : Bool) (xs : List Nat) (r c t j b : Nat) :=
  t < 256 ∧ j < xs.length ∧ b < 2 ∧ row dq t = r ∧
  laneByte t + xs[j]! + 2*b = 2*c

theorem exactSlot {dq xs r c t j b} (h : consecutive xs) :
    Located dq xs r c t j b ↔ Hits dq r c t j b := by
  unfold consecutive at h
  subst xs
  unfold Located Hits
  by_cases hj : j < 8
  · have e : [0,16,32,48,64,80,96,112][j]! = 16*j := by
      have : ∀ i : Fin 8, [0,16,32,48,64,80,96,112][i.val]! = 16*i.val := by decide
      exact this ⟨j,hj⟩
    rw [e]
    rfl
  · simp [hj]

def Covers (p : Program) (kind : Nat) (stores : List Nat) :=
  ∀ v, v < versions kind → ∀ r c, r < 64 → c < 64 →
    let f := Located (kind == 2) (offsets p kind v stores) r c
    f (owner r c) (c/8) (c%2) ∧ ∀ t j b, f t j b → t = owner r c ∧ j = c/8 ∧ b = c%2

theorem covers {p kind allowed} (ok : ready p kind allowed = true)
    {stores} (mem : stores ∈ allowed) : Covers p kind stores := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  intro v hv r c hr hc
  have h : consecutive (offsets p kind v stores) := ok.2 _ mem _ hv
  exact ⟨(exactSlot h).mpr (hits _ _ _ hr hc), fun _ _ _ f => unique ((exactSlot h).mp f)⟩

-- Byte-address theorem for a contiguous [time,2 heads,64] BF16
-- tensor. A points at the first row of one 64-row tile for one head.
-- assume the live register pair at each store holds the specified base
-- and that the corresponding lane is enabled for every required store.
def Writes (dq : Bool) (xs : List Nat) (a r c t j b : Nat) :=
  t < 256 ∧ j < xs.length ∧ b < 2 ∧
    ((a + 256*row dq t + laneByte t) % 2^64 + xs[j]! + 2*b) % 2^64 =
      a + 256*r + 2*c

theorem byteSlot {dq xs a r c t j b} (h : consecutive xs)
    (bound : a + 16255 < 2^64) (hc : c < 64) :
    Writes dq xs a r c t j b ↔ Hits dq r c t j b := by
  have imm (i : Nat) (hi : i < xs.length) : xs[i]! = 16*i ∧ xs[i]! ≤ 112 := by
    unfold consecutive at h
    subst xs
    have all : ∀ z : Fin 8,
        [0,16,32,48,64,80,96,112][z.val]! = 16*z.val ∧
        [0,16,32,48,64,80,96,112][z.val]! ≤ 112 := by decide
    exact all ⟨i,hi⟩
  have len : xs.length = 8 := by unfold consecutive at h; rw [h]; rfl
  by_cases ht : t < 256
  · by_cases hj : j < xs.length
    · by_cases hb : b < 2
      · obtain ⟨x,y⟩ := layout dq ⟨t,ht⟩
        simp only at x y
        obtain ⟨off,small⟩ := imm j hj
        have a1 : a + 256*row dq t + laneByte t < 2^64 := by omega
        have a2 : a + 256*row dq t + laneByte t + xs[j]! + 2*b < 2^64 := by omega
        unfold Writes Hits
        rw [Nat.mod_eq_of_lt a1,Nat.mod_eq_of_lt a2]
        omega
      · simp [Writes,Hits,hb]
    · rw [len] at hj
      simp [Writes,Hits,len,hj]
  · simp [Writes,Hits,ht]

def ByteCover (p : Program) (kind : Nat) (stores : List Nat) :=
  ∀ v, v < versions kind → ∀ a, a + 16255 < 2^64 →
    ∀ r c, r < 64 → c < 64 →
      let f := Writes (kind == 2) (offsets p kind v stores) a r c
      f (owner r c) (c/8) (c%2) ∧ ∀ t j b, f t j b → t = owner r c ∧ j = c/8 ∧ b = c%2

theorem byteCover {p kind allowed} (ok : ready p kind allowed = true)
    {stores} (mem : stores ∈ allowed) : ByteCover p kind stores := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  intro v hv a bound r c hr hc
  have h : consecutive (offsets p kind v stores) := ok.2 _ mem _ hv
  exact ⟨(byteSlot h bound hc).mpr (hits _ _ _ hr hc),
    fun _ _ _ f => unique ((byteSlot h bound hc).mp f)⟩

def Placed (p : Program) (kind group k : Nat) (tr : List Event) :=
  ∀ choices, ∃ stores, run p choices k (initial group) = some (tr,stores) ∧
    Covers p kind stores ∧ ByteCover p kind stores

theorem placed {p kind group k tr allowed}
    (h : GroupTotal p group k tr allowed) (ok : ready p kind allowed = true) :
    Placed p kind group k tr := by
  intro choices
  obtain ⟨stores,mem,e⟩ := h.1 choices
  exact ⟨stores,e,covers ok mem,byteCover ok mem⟩

-- The witness checks immediate masks, shifts and operands. Connecting
-- the resulting registers to the full 64-bit address still requires the
-- reaching definitions, base, stride, carry chain and execution mask.
def vop (op d a b : Nat) := op*2^25 + d*2^17 + b*512 + a

def shape (code : Raw.Code) (kind : Nat) : Bool :=
  let atRow := fun i word => code[i]? == some word
  let shr := fun d n => vop 16 d (128+n) 0
  let mask := fun d imm src => vop 19 d (128+imm) src
  let shl := fun d src => vop 18 d 129 src
  match kind with
  | 0 =>
    atRow 92 (shr 1 2) && atRow 95 (mask 12 15 0) &&
    atRow 98 (mask 13 48 1) && atRow 108 (vop 20 43 (256+13) 12) &&
    atRow 246 (shr 44 3) && atRow 878 (mask 3 6 44) && atRow 883 (shl 3 3)
  | 1 =>
    atRow 218 (mask 132 15 0) && atRow 222 (shr 11 2) &&
    atRow 230 (mask 133 48 11) && atRow 1123 (vop 20 59 (256+133) 132) &&
    atRow 353 (shr 134 3) && atRow 1150 (mask 56 6 134) && atRow 1166 (shl 56 56)
  | 2 =>
    atRow 0 (vop 63 72 256 2) && atRow 216 (mask 71 15 0) &&
    atRow 366 (shr 75 3) && atRow 370 (shr 67 3) &&
    atRow 821 (vop 63 67 (256+75) 1) && atRow 847 (mask 9 6 67) &&
    atRow 850 (0x8f000000+130*256+72) &&
    atRow 852 (Raw.two 0x8600ff00 0x3ffffff0) &&
    atRow 854 (vop 20 8 0 71) && atRow 855 (shl 16 9)
  | _ => false

theorem certify {p kind group k tr allowed}
    (h : check p tr allowed k (initial group) = true ∧ ready p kind allowed = true) :
    GroupTotal p group k tr allowed ∧ Placed p kind group k tr := by
  obtain ⟨runOK,layoutOK⟩ := h
  exact ⟨groupTotal runOK,placed (groupTotal runOK) layoutOK⟩

end Hcu.Attention.Placement
