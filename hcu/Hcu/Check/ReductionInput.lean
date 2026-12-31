import Hcu.Check.Lanes

/-! Physical inner coordinate of one term in an output MMAC.
The first four issues consume rows 64..127, the last four rows 0..63.
Each transposed packet is eight bytes, not the full sixteen of a direct load. -/
namespace Hcu.Attention.ReductionInput
open Output Lanes

def index (i t : Nat) := if i < 4 then 16*(4+i)+t else 16*(i-4)+t
def inverse (j : Nat) := if j < 64 then 4+j/16 else j/16-4

theorem cover (j : Nat) (h : j < 128) :
    inverse j < 8 ∧ index (inverse j) (j%16) = j := by
  unfold inverse index
  split <;> split <;> omega

theorem unique (i t : Nat) (hi : i < 8) (ht : t < 16) :
    index i t < 128 ∧ inverse (index i t) = i ∧ index i t % 16 = t := by
  unfold inverse index
  split <;> split <;> omega

def fromPort : Port → Fetch.Port
  | .out => .v
  | .dv => .dout
  | .dk => .q
  | .dq => .k

def packet (o : Port) (i : Nat) :=
  i/4*Pipeline.length (kind o) + (match o with
    | .out | .dv => 2
    | .dk => 8
    | .dq => 4) + i%4

theorem position (o : Port) (i : Nat) (hi : i < 8) :
    let k := kind o
    let n := packet o i
    n < 2*Pipeline.length k ∧ Fetch.role k n = fromPort o ∧
    Fetch.transposed k n = true ∧ Fetch.packetNo k n = i%4 ∧
    Fetch.half k n = 1-i/4 := by
  suffices ∀ j : Fin 8,
      let k := kind o
      let n := packet o j
      n < 2*Pipeline.length k ∧ Fetch.role k n = fromPort o ∧
        Fetch.transposed k n = true ∧ Fetch.packetNo k n = j.val%4 ∧
        Fetch.half k n = 1-j.val/4 from this ⟨i,hi⟩
  cases o <;> decide +kernel

def Reads (o : Port) (s : Site) (col : Nat) (f : Fetch.State) :=
  ∀ (base : Fetch.Port → Nat), base (fromPort o) + 32768 ≤ 2^64 →
    ∀ i t, i < 8 → t < 16 →
    let lane := s.tid%64
    let d := s.j%4
    let stripe := stripeIndex s.j s.b
    let w := writer lane d stripe t
    let j := (pair lane d stripe t).2%4
    let a := base (fromPort o) + 256*index i t + 128*s.head + 2*col
    index i t < 128 ∧ inverse (index i t) = i ∧ index i t % 16 = t ∧
    index i t = 64*(1-i/4)+score (leftLane lane t) (i%4) (t%4) ∧
    a+2 ≤ base (fromPort o)+32768 ∧
    ∃ start, f.packetsSeen[packet o i]?.bind
      (fun p => Fetch.bufferAddress base p s.head w) = some start ∧
      start+2*j = a ∧ a+2 ≤ start+8

theorem reads {o s row col f} (route : Routed o s row col)
    (head : s.head < 2) (ok : Fetch.Complete (kind o) f) : Reads o s col f := by
  intro base limit i t hi ht lane d stripe w j a
  obtain ⟨lt,port,tr,num,half⟩ := position o i hi
  obtain ⟨_,_,dst,_,all⟩ := route
  obtain ⟨hw,_,r,c,left⟩ := all (i%4) t (by omega) ht
  have access := Fetch.bufferPhysical ok base s.head w (packet o i) head hw lt (port ▸ limit)
  dsimp only at access
  rw [port,tr,num,half,r] at access
  have geom : index i t = 64*(1-i/4)+(16*(i%4)+t) := by unfold index; split <;> omega
  rw [← geom] at access
  obtain ⟨_,_,bound,_,seen⟩ := access
  have eq : Fetch.bufferCol true (i%4) w+j = col := c.trans dst
  have small : j < 4 := Nat.mod_lt _ (by decide)
  have v := unique i t hi ht
  change _ + 2*Fetch.width true ≤ _ at bound
  simp only [Fetch.width,↓reduceIte] at bound
  refine ⟨v.1,v.2.1,v.2.2,?_,?_,_,seen,?_,?_⟩
  · rw [left,geom]
  all_goals unfold a; omega

end Hcu.Attention.ReductionInput
