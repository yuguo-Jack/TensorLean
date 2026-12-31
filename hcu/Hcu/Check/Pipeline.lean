import Std

/-!
Per-wave issue order for the dense BF16 launches. Each counter bound is
used separately for a subsequence, so no order between global-to-LDS
and global-to-vector completions is needed. The required hardware rules
are FIFO within each tracked class, wait bounds, and workgroup visibility
after a barrier reached by all waves. Counters are one-based.
-/
namespace Hcu.Attention.Pipeline

structure Clock where
  sent : Nat := 0
  done : Nat := 0
  visible : Nat := 0

def Clock.send (c : Clock) := {c with sent := c.sent+1}
def Clock.wait (c : Clock) (n : Nat) := {c with done := max c.done (c.sent-n)}
def Clock.publish (c : Clock) := {c with visible := c.done}

-- The device can complete more than requested and can interleave other
-- classes. Only this many completions can be used as evidence.
theorem lowerBound {c : Clock} {n completed : Nat}
    (monotone : c.done ≤ completed) (bound : c.sent ≤ completed + n) :
    (c.wait n).done ≤ completed := by
  simp only [Clock.wait]
  omega

structure Pending where
  localRead : Bool
  id : Nat
  base : Nat
  size : Nat

def Pending.overlap (p : Pending) (d n : Nat) :=
  d < p.base+p.size && p.base < d+n

structure State where
  globalClock : Clock := {}
  buffer : Clock := {}
  ds : Clock := {}
  pending : List Pending := []
  -- eight 2048-byte regions. A 4-dword buffer issue covers two.
  writer : Array Nat := Array.replicate 8 0
  reader : Array Nat := Array.replicate 8 0

def State.wait (s : State) (vm lg : Nat) : State :=
  let g := s.globalClock.wait vm
  let d := s.ds.wait lg
  let live := s.pending.filter fun p => p.id > (if p.localRead then d else g).done
  {s with globalClock := g, ds := d, buffer := s.buffer.wait vm, pending := live}

def State.barrier (s : State) :=
  {s with ds := s.ds.publish, buffer := s.buffer.publish}

def length (k : Nat) := if k == 0 then 6 else if k == 1 then 12 else 8

def Complete (k : Nat) (s : State) : Prop :=
  s.buffer.sent = 2 * length k ∧ s.buffer.visible = s.buffer.sent ∧
  s.ds.visible = s.ds.sent ∧ s.pending.isEmpty = true

instance (k s) : Decidable (Complete k s) := by unfold Complete; infer_instance

-- Expected M0 is stride * waveId + base. Producer waves write
-- disjoint consecutive 1024-byte or 512-byte rows.
def location (k i : Nat) : Nat × Nat :=
  if k == 2 then
    if i < 4 then (1024,4096*i) else (512,2048*(i-4))
  else
    let j := i%6
    if j < 2 then (1024,4096*j) else (512,8192+2048*(j-2))

theorem packet {stride base w lane word : Nat}
    (width : stride = 512 ∨ stride = 1024) (wave : w < 4) (l : lane < 64)
    (b : word < stride/64) :
    let addr := base + w*stride + lane*(stride/64) + word
    addr < base+4*stride ∧ (addr-base)/stride = w ∧
      (addr-base)%stride/(stride/64) = lane ∧ (addr-base)%(stride/64) = word := by
  rcases width with rfl|rfl <;> dsimp <;> omega

-- Resource descriptor, scalar offset and VGPR holding the per-lane
-- global displacement. Their contents are a separate input contract.
def operands (k i : Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => (10,if i%6 == 0 then 12 else if i%6 == 1 then 16 else 24,
           if i%6 < 2 then 48 else 48+i%6)
  | 1 =>
    let j := i%6
    let base := if i%12 >= 6 then 16 else if i < 6 then 5 else 1
    let r := if i%12 < 6 then [129,129,136,137,138,139][j]! else [130,130,131,141,142,143][j]!
    (base,[12,38,40,40,40,40][j]!,if i == 0 then 2 else r)
  | _ =>
    let j := i%8
    let r := if j < 4 && i >= 8 then 11 else 4
    let off := if j >= 4 then 28 else if j%2 == 0 then 12 else if i < 8 then 20 else 26
    (r,off,[65,65,66,66,0,76,77,78][j]!)

def produce (s : State) (k w y : Nat) (m0 : Nat → Nat → Bool) : Option State := do
  let (resource,offset,addr) := operands k s.buffer.sent
  guard (y == offset*2^24 + resource*2^16 + addr)
  let (stride,base) := location k (s.buffer.sent % length k)
  guard (m0 stride base && w == (if stride == 1024 then 0xe05d1000 else 0xe0551000))
  let mut a := s.writer
  let mut r := s.reader
  for j in [base/2048:base/2048+stride/512] do
    guard (a[j]! == 0 || (r[j]! > 0 && r[j]! <= s.ds.visible))
    a := a.set! j (s.buffer.sent+1)
    r := r.set! j 0
  return {s with buffer := s.buffer.send, writer := a, reader := r}

-- A direct stripe consumes one quarter of a 4K packet. Two transposed
-- reads share a 2K packet. Generation numbers cannot be recycled.
def source (k pc visit w : Nat) : Nat × Nat :=
  let trans := w/65536 == 0xd9f0
  let dp := (k == 1 && pc >= 852) || (k == 2 && pc >= 607)
  let band := if k == 2 then (if trans then 4 else if dp then 2 else 0)
              else if trans then (if k == 1 && pc >= 992 then 8 else 2)
              else if dp then 6 else 0
  let bias := if (trans && k != 2) || (!trans && k == 2 && dp) then 8192 else 0
  let off := w%8192
  let i := band + off/(if trans then 2048 else 4096)
  (visit*length k + i+1, (bias+off)/2048)

def destination (w y : Nat) : Option (Nat × Nat) := do
  let op := w/2^25
  let hi := w/65536
  let sub := w/512%256
  if op < 64 then
    guard (op != 62 && !(op == 63 && sub == 2))
    return (w/2^17%256, if op == 63 && sub == 56 then 2 else 1)
  let load := [0xdc48,0xdc50,0xdc5c,0xd87e,0xd9f0,0xd9fe].contains hi
  guard (load || hi/256 == 0xd1 || hi/256 == 0xd2 || hi/256 == 0xd3 || hi == 0xffd4)
  let d := if load then y/2^24 else w%256
  let n := if [0xffd4,0xdc5c,0xd9f0,0xd9fe].contains hi then 4
           else if [0xd1e8,0xd28f,0xd393,0xd394,0xd395].contains hi then 2 else 1
  return (d,n)

def tick (s : State) (k pc visit w y : Nat) (m0 : Nat → Nat → Bool)
    (address : Nat → Nat → Bool) : Option State := do
  let hi := w/65536
  if hi == 0xbf8c then return s.wait (w%16 + w/16384%4*16) (w/256%16)
  if w == 0xbf8a0000 then return s.barrier
  if hi == 0xe05d || hi == 0xe055 then return ← produce s k w y m0
  let some (d,n) := destination w y | return s
  guard (d+n ≤ 256 && !s.pending.any (·.overlap d n))
  if hi == 0xdc5c || hi == 0xdc50 then
    return {s with globalClock := s.globalClock.send, pending := ⟨false,s.globalClock.sent+1,d,n⟩ :: s.pending}
  if hi == 0xd9f0 || hi == 0xd9fe then
    let (id,region) := source k pc visit w
    guard (address (256+y%256) (if hi == 0xd9f0 && k != 2 then 8192 else 0))
    guard (s.writer[region]! == id && id <= s.buffer.visible)
    let ds := s.ds.send
    return {s with ds, reader := s.reader.set! region ds.sent, pending := ⟨true,ds.sent,d,n⟩ :: s.pending}
  return s

end Hcu.Attention.Pipeline
