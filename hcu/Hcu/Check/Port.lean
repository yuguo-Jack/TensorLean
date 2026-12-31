import Hcu.Check.Raw

namespace Hcu.Contiguous.Port
open Attention.Raw

-- Positions in the executed consumer trace after discarding scalar-only
-- instructions. Generation numbers are logical, never encoded as new
-- bits in the machine word.
inductive Op where
  | ds (gen h slot : Nat)
  | load (gen slot : Nat)
  | lg | vm
  | use (gen h j : Nat)
  deriving DecidableEq, Repr

def aWord (page h a : Nat) :=
  let v := if a%2 = 0 then 242 else if h = 0 then 244 else 249
  two (0xd9fe0000 + page*32768 + a/2*4096 + a%2*512 + h*64)
      (16777216*(128+4*a)+v)

def bWord (page s : Nat) :=
  two 0xe05c3000 (0x800cc0e8 + 4096*page + 1026*s)

def aReg (j : Nat) := 128+4*(j%16)+2*(j/32%2)
def bReg (g h j : Nat) := 192+16*(g%2)+8*(j/16%2)+4*h+2*(j/32%2)
def acc (j : Nat) := 4*(j%32)
def word : Op → Nat
  | .ds g h a => aWord (g%2) h a
  | .load g s => bWord (g%2) s
  | .lg => 0xbf8cc07f
  | .vm => 0xbf8c0f70
  | .use g h j => two (0xffd40000+acc j) (triplet (aReg j) (bReg g h j) (acc j))

-- Only these single-word operations and the checked branches are
-- invisible to the vector input projection between PCs 685 and 1426.
def scalarOnly (row : Nat) :=
  [0x80306430,0x80858105,0x82318031,0x86464987,0xbeb20280,0xbee40280,
   0xbf008005,0xbf058105,0xbf058205,0xbf098446,0xbf0b8005,0xbf8a0000,
   0xbf8f0000,0xbf8f0001].contains row

def cycle (g i : Nat) : Op :=
  if i < 16 then .ds g 0 i
  else if i = 16 then .lg
  else if i < 81 then .use g 0 (i-17)
  else if i < 89 then .ds g 1 (i-81)
  else if i < 93 then .load (g+1) (i-89)
  else if i < 101 then .ds g 1 (i-85)
  else if i = 101 then .lg
  else if i < 166 then .use g 1 (i-102)
  else .vm

def event (q : Nat) : Op :=
  if q < 4 then .load 0 q else if q = 4 then .vm
  else cycle ((q-5)/167) ((q-5)%167)

def size (n : Nat) := 5+167*n

def stream (n : Nat) := ((List.range (size n)).map fun q => word (event q)).toArray


-- At each scalar write or comparison affecting the B descriptor, save
-- the number of preceding vector events, the executed PC and its word.
abbrev Update := Nat × Nat × Nat

def touchesB (row : Nat) :=
  [0x80306430,0x82318031,0x80858105,0xbf058105,0xbf058205,
   0xbeb20280,0xbee40280].contains row

def start (cohort g : Nat) :=
  if g = 0 then 692 else 806+363*cohort+181*((g-1)%2)

def changeAt (cohort g j : Nat) : Update :=
  let pc := start cohort g
  if j = 5 then (5+167*g,pc+74,0x80858105)
  else
    let q := if g = 0 then 5 else 5+167*(g-1)+101
    let w := match j with
      | 0 => 0x80306430
      | 1 => 0x82318031
      | 2 => if g = 0 then 0xbf058105 else 0xbf058205
      | 3 => 0xbeb20280
      | _ => 0xbee40280
    (q,pc+j,w)

def changeIndex (k : Nat) :=
  if k < 5 then (0,k) else (1+(k-5)/6,(k-5)%6)

def updates (w n : Nat) : Array Update :=
  ((List.range (5+6*n)).map fun k =>
    let (g,j) := changeIndex k
    changeAt (w/4) g j).toArray

end Hcu.Contiguous.Port
