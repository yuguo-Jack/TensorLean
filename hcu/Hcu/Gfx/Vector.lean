import Hcu.Gfx.State

namespace Hcu.Gfx

def val (x : Cell) : Result Nat := do
  let .num v := x | throw "expected numeric source"
  return v

def lanes (w : Wave) (r lit : Nat) (wide : Bool) : Result Vec := do
  if r < 256 then return Array.replicate 64 (.num (← w.getS r wide lit))
  let k := r-256
  w.readV k (if wide then 2 else 1)
  if !wide then return w.v[k]!
  let mut z := blank
  for l in [:64] do
    if w.exec.testBit l then
      let x ← val w.v[k]![l]!
      let y ← val w.v[k+1]![l]!
      z := z.set! l (.num (x+U*y))
  return z

-- Exact bit patterns for the three positive power-of-two panel divisors
-- admitted by the launch checker. Other inputs cannot use this rule.
def divALU (o x y : Nat) : Result Nat := do
  match o,x,y with
  | 0x10006,1,_ => return 0x3f800000
  | 0x10006,2,_ => return 0x40000000
  | 0x10023,0x3f800000,_ => return 0x3f800000
  | 0x10023,0x40000000,_ => return 0x3f000000
  | 5,0x4f7ffffe,0x3f800000 => return 0x4f7ffffe
  | 5,0x4f7ffffe,0x3f000000 => return 0x4efffffe
  | 0x10007,0x4f7ffffe,_ => return U-512
  | 0x10007,0x4efffffe,_ => return U/2-256
  | 0x10006,16,_ => return 0x41800000
  | 0x10023,0x41800000,_ => return 0x3d800000
  | 5,0x4f7ffffe,0x3d800000 => return 0x4d7ffffe
  | 0x10007,0x4d7ffffe,_ => return U/16-32
  | _,_,_ => throw s!"unsupported panel conversion op={o} x={x} y={y}"

def op3 (o l x y z : Nat) : Result Nat := do
  match o with
  | 0x10 => return y >>> (x%32)
  | 0x11 => return bits (sign y / (2^(x%32) : Int))
  | 0x12 => return y <<< (x%32)
  | 0x13 => return x &&& y
  | 0x14 => return x ||| y
  | 0x34 | 0xd119 => return x+y
  | 0x36 => return U+y-x
  | 0xd11c => return x+y+(if z.testBit l then 1 else 0)
  | 0xd1c8 => return (x >>> (y%32)) % (2^(z%32))
  | 0xd1e8 => return x*y+z
  | 0xd1e9 => return bits (sign x*sign y + (z : Int)) W
  | 0xd1fd => return (x <<< (y%32))+z
  | 0xd1fe => return (x+y) <<< (z%32)
  | 0xd1ff => return x+y+z
  | 0xd200 => return (x <<< (y%32)) ||| z
  | 0xd202 => return x ||| y ||| z
  | 0xd285 => return x*y
  | 0xd28f => return y <<< (x%64)
  | _ => divALU o x y

def atom (o l : Nat) (x y z : Cell) : Result Cell := do
  match o,x,y,z with
  | 0x10001,_,_,_ | 0x10038,_,_,_ => return x
  | 0xd100,_,_,.num m => return if m.testBit l then y else x
  | 0xd1ed,_,_,.num 0x05040100 => return .pair y x
  | 0xd1c8,.dot p n,.num 16,.num 1 => return .tie p n
  | 0xd1ff,.dot p n,.tie q m,.num 32767 =>
    unless p == q && n == m do throw "mixed BF16 tie bit"
    return .bias p n
  | 0x10,.num 16,.bias p n,_ => return .half p n
  | _,.num a,.num b,.num c => return .num (← op3 o l a b c)
  | _,_,_,_ => throw s!"bad operand op={o} lane={l}"

def vector (w : Wave) (i : Ins) : Result Wave := do
  let o := i.op
  let mask := w.exec
  if mask == 0 then return w
  let x ← lanes w i.a i.lit (o == 0x10038)
  if o == 0x10002 then
    for l in [:64] do
      if mask.testBit l then return ← w.putS i.dst (← val x[l]!)
    throw "no first lane"
  let single := o ≥ 0x10000
  let y ← if single then pure (Array.replicate 64 (.num 0)) else lanes w i.b i.lit (o == 0xd28f)
  let mul := o == 0xd1e8 || o == 0xd1e9
  let carry := mul || o == 0xd11c || o == 0xd119
  let wide := mul || o == 0x10038 || o == 0xd28f
  let ternary := [0xd100,0xd11c,0xd1c8,0xd1e8,0xd1e9,0xd1ed,0xd1fd,0xd1fe,0xd1ff,0xd200,0xd202].contains o
  let z ← if ternary then lanes w i.c i.lit (mul || o == 0xd100 || o == 0xd11c)
    else pure (Array.replicate 64 (.num 0))
  let mut flag := 0
  if o == 0xd0c4 || o == 0xd0cc then
    for l in [:64] do
      if !mask.testBit l then continue
      let a ← val x[l]!
      let b ← val y[l]!
      if (if o == 0xd0c4 then sign a > sign b else a > b) then flag := flag + 2^l
    return ← w.putS i.dst flag true
  w.readV i.dst (if wide then 2 else 1)
  let mut lo := w.v[i.dst]!
  let mut hi := if wide then w.v[i.dst+1]! else blank
  for l in [:64] do
    if !mask.testBit l then continue
    let v ← atom o l x[l]! y[l]! z[l]!
    match v with
    | .num n =>
      lo := lo.set! l (.num (n%U))
      if wide then hi := hi.set! l (.num (n/U%U))
      if carry && n ≥ (if wide then W else U) then flag := flag+2^l
    | .empty => throw "undefined lane"
    | _ =>
      if wide || carry then throw "symbolic wide operation"
      lo := lo.set! l v
  let w := w.writeV i.dst lo
  let w := if wide then w.writeV (i.dst+1) hi else w
  if carry then
    -- Signed MAD's carry-out is not modeled. Poison both result words
    -- of its flag pair so an unexpected later read fails.
    if o == 0xd1e9 then
      unless i.extra+1 < 128 && w.clear i.extra 2 do throw "MAD flag destination"
      return {w with s := (w.s.set! i.extra U).set! (i.extra+1) U}
    return ← w.putS i.extra flag true
  return w

end Hcu.Gfx
