import Hcu.Check.MaskedGrid

/-! The two A producers and the MMAC consumers address the same 16-byte
    vectors. Workgroup-local addresses below are byte offsets. Epochs model
    jointly reached barriers, after finite straight-line regions. -/
namespace Hcu.Masked.Memory

def writeDirect (g strip wave lane : Nat) :=
  16384*(g%2) + 4096*strip + 1024*wave + 16*lane

def writePredicated (g strip wave lane : Nat) :=
  16384*(g%2) + 4096*strip + 1024*wave + 256*(lane/16) + 16*(lane%16)

def readA (g row k : Nat) :=
  16384*(g%2) + 4096*(row/16) + 1024*(k/32) + 256*(k%32/8) + 16*(row%16)

theorem producer (g r k : Nat) (hr : r < 64) (hk : k < 128) :
    ∃ strip wave lane, strip < 4 ∧ wave < 4 ∧ lane < 64 ∧
      16*strip+lane%16 = r ∧
      32*wave+8*(lane/16)+k%8 = k ∧
      writePredicated g strip wave lane = readA g r k ∧
      writeDirect g strip wave lane = readA g r k ∧
      readA g r k % 16 = 0 ∧ readA g r k + 16 ≤ 32768 ∧
      ∀ i w l, i < 4 → w < 4 → l < 64 → writeDirect g i w l = readA g r k →
        (i,w,l) = (strip,wave,lane) := by
  refine ⟨r/16,k/32,16*(k%32/8)+r%16,by omega,by omega,by omega,
          by omega,by omega,?_,?_,?_,?_,?_⟩
  · unfold writePredicated readA
    omega
  · unfold writeDirect readA
    omega
  · unfold readA
    omega
  · unfold readA
    omega
  · intro i w l hi hw hl h
    unfold writeDirect readA at h
    simp only [Prod.mk.injEq]
    omega

theorem sameVector {g h r s k t : Nat} (hr : r < 64) (hs : s < 64)
    (hk : k < 128) (ht : t < 128) :
    readA g r k = readA h s t ↔ g%2 = h%2 ∧ r = s ∧ k/8 = t/8 := by
  unfold readA
  omega

theorem protectedRead {n : Nat} (timing : PingPong.Schedule n) {g h r s k t : Nat}
    (hr : r < 64) (hs : s < 64) (hk : k < 128) (ht : t < 128)
    (later : g < h) (valid : h < n) (alias : readA g r k = readA h s t) :
    timing.write g < timing.read g ∧ timing.done g < timing.write h :=
  ⟨PingPong.publish timing g (by omega),
   PingPong.reuse timing later valid ((sameVector hr hs hk ht).mp alias).1⟩

-- One 32-column permutation per B slab. No finite K enumeration.
theorem packed {n j k : Nat} (width : n = 256 ∨ n = 512 ∨ n = 4096) (col : j < n) :
    unpack n (pack n j k) = (j,k) ∧
    ∀ depth, k < 128*depth → pack n j k < n*(128*depth) := by
  have ord := order.1 ⟨j%32, by omega⟩
  dsimp only at ord
  have hs := ord.1
  have inv := ord.2
  let q := 32*(j/32) + shuffle (j%32)
  have qsmall : q < n := by unfold q; rcases width with rfl | rfl | rfl <;> omega
  let u := k/32*(n/16)+q/16
  let y := u*4+k%32/8
  let z := y*16+q%16
  let p := z*8+k%8
  have p8 : p/8=z := by unfold p; omega
  have p128 : p/128=y := by unfold p z; omega
  have p512 : p/512=u := by unfold p z y; omega
  have back : p/512 % (n/16)*16 + p/8%16 = q := by
    rw [p512,p8]
    unfold z u
    rcases width with rfl | rfl | rfl <;> omega
  have group : p/512/(n/16) = k/32 := by
    rw [p512]
    unfold u
    rcases width with rfl | rfl | rfl <;> omega
  have small : q%32 = shuffle (j%32) := by unfold q; omega
  have upper : q/32 = j/32 := by unfold q; omega
  change unpack n p = (j,k) ∧ ∀ depth, k < 128*depth → p < n*(128*depth)
  constructor
  · unfold unpack
    dsimp only
    rw [back, group, p128, upper, small, inv]
    simp only [Prod.mk.injEq]
    unfold p z y
    omega
  · intro depth hk
    unfold p z y u
    rcases width with rfl | rfl | rfl <;> omega

-- Barrier abstraction. pos w is the number of arrivals of wave w.
-- No wave may get more than one event ahead of the group release count.
structure State (n : Nat) where
  gate : Nat
  pos : Fin 4 → Nat
  lo : ∀ w, gate ≤ pos w
  hi : ∀ w, pos w ≤ gate+1
  limit : ∀ w, pos w ≤ n

variable {n : Nat}

def mass (s : State n) := s.gate + s.pos 0 + s.pos 1 + s.pos 2 + s.pos 3

inductive Step (s : State n) : State n → Prop where
  | arrive (w : Fin 4) (ready : s.pos w = s.gate) (lt : s.gate < n)
      (t : State n) (keep : t.gate = s.gate)
      (inc : ∀ i, t.pos i = if i = w then s.pos i + 1 else s.pos i) : Step s t
  | release (all : ∀ w, s.pos w = s.gate+1)
      (t : State n) (inc : t.gate = s.gate+1) (same : t.pos = s.pos) : Step s t

theorem progress (s : State n) (more : s.gate < n) : ∃ t, Step s t := by
  by_cases ready : ∃ w, s.pos w = s.gate
  · obtain ⟨w,hw⟩ := ready
    let t : State n := {
      gate := s.gate
      pos := fun i => if i=w then s.pos i+1 else s.pos i
      lo := by intro i; have := s.lo i; split <;> omega
      hi := by intro i; have := s.hi i; split <;> subst_vars <;> omega
      limit := by intro i; have := s.limit i; split <;> subst_vars <;> omega
    }
    exact ⟨t,.arrive w hw more t rfl fun _ => rfl⟩
  · have all : ∀ w, s.pos w = s.gate+1 := by
      intro w
      have lo := s.lo w
      have hi := s.hi w
      have ne : s.pos w ≠ s.gate := fun h => ready ⟨w,h⟩
      omega
    let t : State n := {
      gate := s.gate+1
      pos := s.pos
      lo := fun w => by rw [all w]; omega
      hi := by intro i; have := s.hi i; omega
      limit := s.limit
    }
    exact ⟨t,.release all t rfl rfl⟩

theorem decreasing {s t : State n} (h : Step s t) : 5*n - mass t < 5*n - mass s := by
  have bound : mass t ≤ 5*n := by
    have := t.lo 0
    have := t.limit 0
    have := t.limit 1
    have := t.limit 2
    have := t.limit 3
    unfold mass
    omega
  have inc : mass t = mass s + 1 := by
    cases h with
    | release _ _ hg hp => unfold mass; rw [hg,hp]; omega
    | arrive w _ _ _ hg hp =>
      have choices : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases choices with rfl | rfl | rfl | rfl <;> simp [mass,hg,hp] <;> omega
  omega

-- Compress the arithmetic and barrier obligations together with every
-- grid certificate. The projected epochs assume the observed uniform
-- barrier sequence and finite progress of memory operations.
def Safe (s : Grid.Shape) (ts : List Grid.Tile) : Prop :=
  Grid.Valid s ts ∧
  (∀ j k, j < 256*s.panels → k < 128*s.depth →
    unpack (256*s.panels) (pack (256*s.panels) j k) = (j,k) ∧
    pack (256*s.panels) j k < 256*s.panels*(128*s.depth)) ∧
  (∀ g r k, r < 64 → k < 128 →
    ∃ strip wave lane, strip < 4 ∧ wave < 4 ∧ lane < 64 ∧
      16*strip+lane%16 = r ∧ 32*wave+8*(lane/16)+k%8 = k ∧
      writePredicated g strip wave lane = readA g r k ∧
      writeDirect g strip wave lane = readA g r k ∧ readA g r k + 16 ≤ 32768) ∧
  (∀ (timing : PingPong.Schedule s.depth) g h r u k t,
    r < 64 → u < 64 → k < 128 → t < 128 → g < h → h < s.depth →
    readA g r k = readA h u t →
    timing.write g < timing.read g ∧ timing.done g < timing.write h) ∧
  ∀ jobs, let n := jobs*(s.depth+1)
          ∀ st : State n, (st.gate < n → ∃ t, Step st t) ∧
            ∀ t, Step st t → 5*n - mass t < 5*n - mass st

theorem certify {s : Grid.Shape} {ts : List Grid.Tile}
    (ok : Grid.gridOK s ts = true) (width : 256*s.panels = 256 ∨ 256*s.panels = 512 ∨ 256*s.panels = 4096) :
    Safe s ts := by
  refine ⟨Grid.certify ok,?_,?_,?_,?_⟩
  · intro j k hj hk
    have h := packed (k := k) width hj
    exact ⟨h.1,h.2 _ hk⟩
  · intro g r k hr hk
    obtain ⟨i,w,l,a,b,c,d,e,f,h,_,endBound,_⟩ := producer g r k hr hk
    exact ⟨i,w,l,a,b,c,d,e,f,h,endBound⟩
  · intro timing g h r u k t
    exact protectedRead timing
  · intro jobs n st
    exact ⟨progress st,fun _ step => decreasing step⟩

end Hcu.Masked.Memory
