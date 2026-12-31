import Hcu.Check.CausalPath

namespace Hcu.Attention.KVHead
open Raw

-- First (partial) query tile of each reverse traversal. The 16 LSE
-- words per lane are four groups of four, not 16 consecutive rows.
def base (a : Bool) := if a then 2702 else 794
def atLoad (a : Bool) (j : Nat) := base a + if j == 15 then (if a then 118 else 124)
  else if j == 14 then 105 else 8+14*(j/2)+6*(j%2)
def testPC (a : Bool) (j : Nat) := atLoad a j - if j == 15 then 2 else 1
def delta (j : Nat) := 16*(j/4) + j%4
def reg (a : Bool) (j : Nat) := 51-a.toNat+20*(j/4)+j%4
def low (t : Nat) := (t >>> 2) &&& 12
def picked (t j : Nat) := low t ||| delta j
def live (t j : Nat) := if j == 15 then !(decide (1 ≤ picked t j)) else decide (1 > picked t j)
def opened (w j : Nat) := (List.range 64).any fun l => live (64*w+l) j

def branch (i : Nat) : Option Bool :=
  if i < 801 || (916 < i && i < 2709) || i > 2818 then none
  else
    let a := decide (i ≥ 2709)
    ((List.range 16).find? (fun j => testPC a j == i)).map (· != 0)

def word (a : Bool) (j : Nat) :=
  two (0xdc508000+4*delta j) (1+65536*(if a then 44 else 92)+16777216*reg a j)

def one (a : Bool) (j : Nat) : List (Nat × Nat) :=
  let p := atLoad a j
  let b := base a
  let v := 147-a.toNat
  let limit := if a then 4 else 2
  let old := 2*a.toNat
  let shift := 0x24020082+512*v
  let save := 0xbe80206a+65536*old
  let restore := 0x87fe007e+256*old
  let fill := fun k => two (0x7e0002ff+131072*reg a k) 0x7f800000
  let load := [(p,word a j),(p+1,restore)]
  if j == 15 then
    let tmp := if a then 6 else 3
    [(b+107,0x280200b3+512*v),(b+108,0x7e000280+131072*(v+1)),
     (b+109,0x7d860200+limit),(b+110,save),(b+111,0x8880007e+65792*old),
     (b+112,two (0xbe8000ff+65536*tmp) 0x7f800000),(p-5,0xbe802100+65537*old),
     (p-4,0x7e000200+131072*reg a j+tmp),(p-3,0x88fe007e+256*old),
     (p-2,0xbf880003),(p-1,shift)] ++ load
  else
    let comp := if j == 0 then
        [(b,0x2600568c+131072*v),(b+1,if a then 0x81840448 else 0x81820441),
         (b+2,fill 1),(b+3,fill 0),(b+4,0x7d880000+512*v+limit),(b+5,shift)]
      else
        let start := b+10+14*((j-1)/2)+6*((j-1)%2)
        let init := if j%2 == 1 then [] else if j == 14 then [(p-4,fill j)]
          else [(p-5,fill (j+1)),(p-4,fill j)]
        [(start,0x28040080+512*v+delta j),(p-3,0x7d880400+limit)] ++ init
    comp ++ [(p-2,save),(p-1,0xbf880002)] ++ load

def ops : List (Nat × Nat) :=
  [(425,0x20560082),(2377,0x20560082),(202,0x8e408609),(205,0x8184c040),
   (2173,0x8e3a862f),(2175,0x8184c03a)] ++
  [false,true].flatMap fun a => (List.range 16).flatMap (one a)

theorem selection {t j : Nat} (ht : t < 256) (hj : j < 16) :
    picked t j = low t + delta j ∧ low t = 4*(t%64/16) ∧
    (live t j = true ↔ j = 0 ∧ t%64 < 16) := by
  have h : low t = 4*(t%64/16) := by
    suffices ∀ u : Fin 256, low u = 4*(u.val%64/16) from this ⟨_,ht⟩
    decide +kernel
  have p : picked t j = low t + delta j := by
    have k : ∀ x : Fin 4, ∀ y : Fin 16, 4*x.val ||| delta y = 4*x.val+delta y := by decide +kernel
    rw [picked,h]
    exact k ⟨_,by omega⟩ ⟨_,hj⟩
  refine ⟨p,h,?_⟩
  unfold live
  rw [p,h]
  unfold delta
  split <;> simp <;> omega

theorem wave {w j : Nat} (hw : w < 4) (hj : j < 16) (a : Bool) :
    branch (testPC a j) = some (!opened w j) ∧ (opened w j = true ↔ j = 0) := by
  have u : (opened w j = true ↔ j = 0) := by
    simp only [opened,List.any_eq_true,List.mem_range]
    constructor
    · rintro ⟨l,hl,e⟩
      exact ((selection (by omega : 64*w+l < 256) hj).2.2.mp e).1
    · intro h
      exact ⟨0,by decide,(selection (by omega : 64*w+0 < 256) hj).2.2.mpr ⟨h,by omega⟩⟩
  have b : ∀ i : Fin 16, branch (testPC a i) = some (i.val != 0) := by cases a <;> decide +kernel
  refine ⟨?_,u⟩
  rw [b ⟨j,hj⟩]
  change some (j != 0) = some (!opened w j)
  by_cases h : j = 0
  · rw [u.mpr h,h]; rfl
  · simp [Bool.eq_false_iff.mpr (mt u.mp h),h]

#print axioms selection
#print axioms wave
end Hcu.Attention.KVHead
