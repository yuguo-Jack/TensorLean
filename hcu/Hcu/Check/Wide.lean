import Hcu.Check.Delta

namespace Hcu.Attention.Wide
open Delta Butterfly

-- The causal BF16 launch has 129 rows in two 128-row blocks. Each
-- thread reads two packets 64 columns apart, not 16 adjacent halves.
def arg (i : Nat) : Word :=
  match i with
  | 0x88 | 0x2c0 | 0xc4 => .num 256
  | 0x90 | 0x2c8 | 0x238 => .num 128
  | 0xb4 => .num 129
  | _ => Delta.arg i

def row (x t j : Nat) := 128*x + t/8 + 32*j
def offset (h r l b : Nat) := 512*r + 256*h + 16*l + 128*b
def loadPC (k : Nat) := [197,211,253,267,309,323,365,379,415,429,469,483,523,537,577,591][k]?.getD 0
def storePC (j : Nat) := [731,764,797,830][j]?.getD 0

def events (h x t : Nat) : List Event :=
  (((List.range 16).filter fun i => row x t (i%8/2) < 129).map fun i =>
    (loadPC i,i/8,offset h (row x t (i%8/2)) (t%8) (i%2))) ++
  if t%8 = 0 then (List.range 4).map fun j => (storePC j,2,1024*h+4*row x t j) else []

def stripes := [185,237,293,349,403,453,507,561]
def leaders := [726,759,792,825]

-- The outer eight saveexecs test row bounds. The inner two test the
-- column range. For the mixed last wave, inactive lanes skip VGPR
-- writes but execute the same SGPR instructions as their peers.
def run (c : Array Inst) (h x t : Nat) : Except Nat (List Event) := do
  let mut f : Delta.File := Array.replicate 512 .lost
  f := put2 (f.set! 8 (.num h)) 6 (.num x) (.num 0)
  f := put2 (f.set! 256 (.num t)) 126 (bits true) (bits true)
  let mut log : List Event := []
  let mut next := 0
  let mut wave := true
  let mut outer := 0
  let mut stores := 0
  let mut gathers := 0
  for pc in [:c.size] do
    if pc < next then continue
    let i := c[pc]!
    let d := i.dst
    let active := get f 126 == bits true
    match i.op with
    | .arg =>
      unless i.y == 4 do throw pc
      for j in [:i.z] do f := f.set! (d+j) (arg (i.x+4*j))
    | .vor =>
      let .num u := get f i.x | throw pc
      let .num v := get f i.y | throw pc
      f := f.set! d (.num (u ||| v))
    | .bz | .bnz | .vz =>
      let cc := if i.op == .vz then 106 else 254
      let .num v := get f cc | throw pc
      unless (if i.op == .vz then pair f cc && (v == mask || v == 0) else v ≤ 1) do throw pc
      if (v == 0) != (i.op == .bnz) then
        unless pc < d && d < c.size do throw pc
        next := d
    | .save =>
      unless pair f i.x && pair f 126 do throw pc
      let mut keep := true
      if stripes.contains pc then
        unless active && stripes[outer]? == some pc do throw pc
        let j := outer%4
        keep := decide (row x t j < 129)
        wave := decide (row x (64*(t/64)) j < 129)
        outer := outer+1
      else if leaders.contains pc then
        unless active && leaders[stores]? == some pc do throw pc
        keep := t%8 == 0
        wave := true
      else
        unless outer > 0 && wave && pc < 600 do throw pc
      unless get f i.x == bits keep do throw pc
      f := put2 (put2 f d (bits active) (bits active)) 126
        (bits (active && keep)) (bits (active && keep))
    | .ez =>
      unless d > pc && d < c.size && c[d]!.op == .either do
        unless d == 831 && wave do throw pc
      if !wave then next := d
    | .read =>
      if active then
        let .lo p off := get f i.x | throw pc
        unless get f (i.x+1) == .hi p off && off+i.y+16 ≤ 66048 do throw pc
        log := (pc,p,off+i.y)::log
        for j in [:4] do f := f.set! (d+j) .lost
    | .kill =>
      if !active then continue
      -- For a padded row every source at every exchange must be
      -- proved zero in every lane of the eight-lane group. The checked
      -- 4,2,1 exchanges cannot leave that group.
      if [685,711,725,752,755,758,785,788,791,818,821,824].contains pc then
        unless gathers/3 == stores do throw pc
        if row x t stores >= 129 && get f i.y != .num 0 then throw pc
        gathers := gathers+1
      let old := f
      for j in [:i.x] do
        let zero := i.y != 0 && get old (i.y+j) == .num 0 && get old (i.z+j) == .num 0 &&
          get old i.aux == .num 0
        f := f.set! (d+j) (if zero then .num 0 else .lost)
    | .write =>
      if active && row x t stores >= 129 && get f i.z != .num 0 then throw pc
      unless active == (t%8 == 0) && pair f 126 && get f 33 == .num 0x3f800000 do throw pc
      let .lo 2 off := get f i.x | throw pc
      let .num v := get f d | throw pc
      unless get f (i.x+1) == .hi 2 off && off+v+i.y+4 ≤ 2048 do throw pc
      if active then log := (pc,2,off+v+i.y)::log
      stores := stores+1
    | .halt =>
      unless pc == 831 && pc+1 == c.size && outer == 8 && stores == 4 && gathers == 12 do throw pc
      return log.reverse
    | _ =>
      if !active && i.dst >= 256 then continue
      let some g := alu f i | throw pc
      f := g
  throw c.size

def accepted (c : Array Inst) :=
  (List.range 2).all fun h => (List.range 2).all fun x => (List.range 256).all fun t =>
    decide ((run c h x t).toOption = some (events h x t))

def Replayed (c : Array Inst) :=
  ∀ h x t, h < 2 → x < 2 → t < 256 → (run c h x t).toOption = some (events h x t)

theorem replay {c} (ok : accepted c = true) : Replayed c := by
  simp only [accepted,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact fun h x t hh hx ht => ok h hh x hx t ht

end Hcu.Attention.Wide

namespace Hcu.Attention.Wide
open Delta Butterfly

def owner (r : Nat) := 8*(r%32)
def stripe (r : Nat) := r%128/32

def Written (c : Array Inst) (h r : Nat) :=
  ∃ log, (run c h (r/128) (owner r)).toOption = some log ∧
    (storePC (stripe r),2,1024*h+4*r) ∈ log ∧
    ∀ h' x t pc xs, h' < 2 → x < 2 → t < 256 → (run c h' x t).toOption = some xs →
      (pc,2,1024*h+4*r) ∈ xs →
      h' = h ∧ x = r/128 ∧ t = owner r ∧ pc = storePC (stripe r)

theorem writer {c h r} (ok : Replayed c) (hh : h < 2) (hr : r < 256) :
    Written c h r := by
  refine ⟨_,ok h (r/128) (owner r) hh (by omega) (by unfold owner; omega),?_,?_⟩
  · unfold events
    simp only [show owner r % 8 = 0 by unfold owner; omega, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨stripe r,List.mem_range.mpr (by unfold stripe; omega),?_⟩)
    have eq : row (r/128) (owner r) (stripe r) = r := by
      unfold owner row stripe
      omega
    rw [eq]
  intro h' x t pc xs ha hx ht actual mem
  rw [ok h' x t ha hx ht,Option.some.injEq] at actual
  rw [← actual,events] at mem
  rcases List.mem_append.mp mem with a|b
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp a
    simp only [List.mem_filter,List.mem_range,Prod.mk.injEq] at hj e
    omega
  split at b
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp b
    simp only [List.mem_range,Prod.mk.injEq,row] at hj e
    unfold owner
    have : j = stripe r := by unfold stripe; omega
    exact ⟨by omega,by omega,by omega,e.1.symm.trans (congrArg storePC this)⟩
  · simp at b

-- A column is not addressed as a contiguous 16-element per-lane
-- interval: the second packet carries columns 64..127.
theorem pairAt {c h r d} (ok : Replayed c) (hh : h < 2) (hr : r < 129) (hd : d < 128) :
    let t := owner r + d%64/8
    let j := 2*stripe r + d/64
    ∃ log u, (run c h (r/128) t).toOption = some log ∧
      (loadPC j,0,u) ∈ log ∧ (loadPC (j+8),1,u) ∈ log ∧
      u+2*(d%8) = 512*r+256*h+2*d ∧ u+16 ≤ 66048 := by
  intro t j
  have ht : t < 256 := by unfold t owner; omega
  have hj : j < 8 := by unfold j stripe; omega
  have eq : row (r/128) t (j%8/2) = r := by unfold row t owner j stripe; omega
  refine ⟨_,offset h r (t%8) (j%2),ok h _ t hh (by omega) ht,?_,?_,?_⟩
  · apply List.mem_append_left
    refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
    · simpa [eq] using hr
    rw [eq,Nat.div_eq_of_lt hj]
  · apply List.mem_append_left
    refine List.mem_map.mpr ⟨j+8,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
    · simpa [eq] using hr
    rw [show (j+8)%8 = j%8 by omega,eq,show (j+8)/8 = 1 by omega,show (j+8)%2 = j%2 by omega]
  unfold offset t owner j
  omega

theorem bounds {c h x t log pc p u} (ok : Replayed c) (hh : h < 2)
    (hx : x < 2) (ht : t < 256) (tr : (run c h x t).toOption = some log)
    (mem : (pc,p,u) ∈ log) :
    (p < 2 ∧ u+16 ≤ 66048 ∧ u/512 < 129) ∨
    (p = 2 ∧ t%8 = 0 ∧ u+4 ≤ 2048) := by
  rw [ok h x t hh hx ht,Option.some.injEq] at tr
  rw [← tr,events] at mem
  rcases List.mem_append.mp mem with a|b
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp a
    simp only [List.mem_filter,List.mem_range,Prod.mk.injEq,offset,decide_eq_true_eq] at hj e
    left
    omega
  split at b
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp b
    simp only [List.mem_range,Prod.mk.injEq,row] at hj e
    right
    omega
  · simp at b

def paired (ps : Pairs) := (List.range 4).all fun j => decide (Valid (16,j,ps j))
def Checked (c : Array Inst) (ps : Pairs) :=
  Replayed c ∧ (∀ j, j < 4 → Valid (16,j,ps j)) ∧
  (∀ h r, h < 2 → r < 256 → Written c h r) ∧
  ∀ h x t log pc p u, h < 2 → x < 2 → t < 256 → (run c h x t).toOption = some log →
    (pc,p,u) ∈ log → (p < 2 ∧ u+16 ≤ 66048 ∧ u/512 < 129) ∨
    (p = 2 ∧ t%8 = 0 ∧ u+4 ≤ 2048)

theorem certify {c ps} (ok : accepted c = true ∧ paired ps = true) : Checked c ps := by
  simp only [paired,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have yes := replay ok.1
  exact ⟨yes,ok.2,fun _ _ => writer yes,fun _ _ _ _ _ _ _ => bounds yes⟩

end Hcu.Attention.Wide
