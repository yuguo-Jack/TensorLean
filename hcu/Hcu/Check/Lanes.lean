import Hcu.Check.Axis
import Hcu.Check.Entry

/-!
Compose the two measured LDS lane maps with the producer packet layout.
All rows and columns are relative to a 64 by 64 tile. The outer half
and base pointer are supplied by Fetch.bufferPhysical and Fetch.physical.
-/
namespace Hcu.Attention.Lanes
open Fetch

def leftLane (lane t : Nat) := lane%16 + 16*(t/4)
def rightLane (lane d t : Nat) := 4*d + lane/16 + 16*(t/4)

-- For a direct read lane b consumes the 16 bytes of producer thread
-- 64*stripe+b. The MMAC selects the low or high pair in those bytes.
def producer (lane d stripe t : Nat) := 64*stripe+rightLane lane d t
def score (lane d stripe : Nat) := 16*d+4*(lane/16)+stripe

def Direct (lane d stripe part t : Nat) :=
  let r := producer lane d stripe t
  let a := leftLane lane t
  let j := 4*(part%2)+t%4
  let u := Axis.component false part t
  r < 256 ∧ a < 64 ∧ j < 8 ∧ u < 64 ∧
    a%16 = lane%16 ∧
    col (part/2) a + j = u ∧
    bufferCol false (part/2) r + j = u ∧
    bufferRow false (part/2) r = score lane d stripe

theorem direct (lane d stripe part t : Nat) (hl : lane < 64) (hd : d < 4)
    (hs : stripe < 4) (hp : part < 4) (ht : t < 16) :
    Direct lane d stripe part t := by
  have h : rightLane lane d t < 64 := by unfold rightLane; omega
  have l : rightLane lane d t % 16 = 4*d + lane/16 := by unfold rightLane; omega
  have q : rightLane lane d t / 16 = t/4 := by unfold rightLane; omega
  have a : producer lane d stripe t % 16 = 4*d+lane/16 := by unfold producer; omega
  have b : producer lane d stripe t / 64 = stripe := by unfold producer; omega
  have c : producer lane d stripe t / 16 % 4 = t/4 := by unfold producer; omega
  simp [Direct,bufferCol,bufferRow,col,Axis.component,a,b,c,score]
  unfold leftLane producer
  omega

-- Transposed packet j is written in units of eight bytes per thread.
-- The peer address advances by 16 bytes, so it covers TWO producers.
def pair (lane d stripe t : Nat) :=
  Axis.peer lane d (2*(stripe%2)) t
def writer (lane d stripe t : Nat) :=
  128*(stripe/2) + 2*(pair lane d stripe t).1 + (pair lane d stripe t).2/4

def outCol (lane d stripe : Nat) := 32*(stripe/2)+8*d+2*(lane/16)+stripe%2

def Transpose (lane d stripe part t : Nat) :=
  let p := pair lane d stripe t
  let w := writer lane d stripe t
  let j := p.2%4
  w < 256 ∧
    8*w+2*j = 1024*(stripe/2)+16*p.1+2*p.2 ∧
    bufferRow true part w = 16*part+t ∧
    bufferCol true part w+j = outCol lane d stripe ∧
    score (leftLane lane t) part (t%4) = 16*part+t

theorem transpose (lane d stripe part t : Nat) (hl : lane < 64) (hd : d < 4)
    (hs : stripe < 4) (ht : t < 16) :
    Transpose lane d stripe part t := by
  have peer := Axis.transpose lane d (2*(stripe%2)) t part hl hd (by omega) ht
  have p1 : (pair lane d stripe t).1 = 16*(t/4)+d+4*(t%4) := peer.1
  have p2 : (pair lane d stripe t).2 = 2*(lane/16)+stripe%2 := by
    unfold pair
    rw [peer.2.1]
    omega
  have normalized : (pair lane d stripe t).1 = 4*t+d := by omega
  have offset : writer lane d stripe t =
      128*(stripe/2)+8*t+2*d+(pair lane d stripe t).2/4 := by
    unfold writer; omega
  have div : writer lane d stripe t / 8 = 16*(stripe/2)+t := by omega
  have a : writer lane d stripe t / 128 = stripe/2 := by unfold writer; omega
  have b : writer lane d stripe t / 8 % 16 = t := by rw [div]; omega
  have c : writer lane d stripe t % 8 = 2*d+(pair lane d stripe t).2/4 := by
    unfold writer; omega
  simp only [Transpose,bufferRow,bufferCol,↓reduceIte,a,b,c,outCol,score,leftLane,true_and]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

-- Axis.component names a position in the lane-local, blocked view.
-- This conversion gives the time coordinate after the LDS exchange.
def unshuffle (i : Nat) := 16*(i%16/4)+4*(i%4)+i/16

theorem time (part t : Nat) (hp : part < 4) (ht : t < 16) :
    unshuffle (Axis.component true part t) = 16*part+t := by
  let i := 16*(t%4)+4*part+t/4
  have a : i/16 = t%4 := by unfold i; omega
  have b : i%16 = 4*part+t/4 := by unfold i; omega
  have c : i%4 = t/4 := by unfold i; omega
  change 16*(i%16/4)+4*(i%4)+i/16 = _
  rw [a,b,c]
  omega

def aligned := ∀ lane d stripe part t : Nat, lane < 64 → d < 4 → stripe < 4 →
  part < 4 → t < 16 → Direct lane d stripe part t ∧ Transpose lane d stripe part t ∧
    unshuffle (Axis.component true part t) = 16*part+t

theorem alignment : aligned :=
  fun l d s p t hl hd hs hp ht =>
    ⟨direct l d s p t hl hd hs hp ht,transpose l d s p t hl hd hs ht,time p t hp ht⟩


open Output

def halfIndex (o : Output.Port) (v : Nat) : Nat :=
  match o with
  | .out => 0
  | .dk | .dv => v/2
  | .dq => v

def stripeIndex (j b : Nat) := 2*(j/4)+b

def path (o : Output.Port) (v j b : Nat) (visit part : Nat) :=
  Operands.outputPC (kind o) visit (halfIndex o v) (stripeIndex j b) part
    (o == .dk || o == .dq)

def pcOf : History.Action → Option Nat
  | .mac pc _ _ => some pc
  | .rescale => none

def expectedPCs (o : Output.Port) (v j b : Nat) :=
  let a := (List.range 4).map (fun t => some (path o v j b 0 t))
  let z := (List.range 4).map (fun t => some (path o v j b 1 t))
  if o = .out then a ++ [none] ++ z else a ++ z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pcs (o : Output.Port) (v j b : Nat) (hv : v < Placement.versions (kind o))
    (hj : j < 8) (hb : b < 2) :
    (History.schedule o (Entry.firstPC o v j + b)).map pcOf = expectedPCs o v j b := by
  suffices ∀ (v : Fin (Placement.versions (kind o))) (j : Fin 8) (b : Fin 2),
      (History.schedule o (Entry.firstPC o v j + b)).map pcOf = expectedPCs o v j b from
    this ⟨v,hv⟩ ⟨j,hj⟩ ⟨b,hb⟩
  cases o <;> decide +kernel

def Routed (o : Output.Port) (s : Site) (r c : Nat) : Prop :=
  let stripe := stripeIndex s.j s.b
  stripe < 4 ∧
  r = 64*tile o s + 16*(s.tid/64) + s.tid%16 ∧
  outCol (s.tid%64) (s.j%4) stripe = c ∧
  (History.schedule o (Entry.firstPC o s.ver s.j + s.b)).map pcOf =
    expectedPCs o s.ver s.j s.b ∧
  ∀ part t, part < 4 → t < 16 →
    Transpose (s.tid%64) (s.j%4) stripe part t

theorem routed {o s} (l : Legal o s) :
    Routed o s (Output.time o s) (Output.col s) := by
  have hv := (Output.bounds l).2.1
  obtain ⟨_,_,ht,hj,hb⟩ := l
  obtain ⟨a,b⟩ := Placement.layout (o == .dq) ⟨s.tid,ht⟩
  simp only at a b
  have hs : stripeIndex s.j s.b < 4 := by unfold stripeIndex; omega
  refine ⟨hs,?_,?_,pcs o s.ver s.j s.b hv hj hb,?_⟩
  · unfold Output.time
    rw [a,Nat.add_assoc]
  · unfold Output.col outCol stripeIndex
    rw [b]
    omega
  · intro part t _ lt
    exact transpose _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hs lt

end Hcu.Attention.Lanes
