import Init
namespace Mark28
/- The arithmetic layer is separate so that bulk finite checks need only Init. -/
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
def pop (v : Nat) : Nat → Nat
| 0 => 0
| k+1 => pop v k + ((v >>> k) &&& 1)

/-- At position x in this bitmap, test whether x and m share at least r of the low n bits. -/
def tab (m : Nat) : Nat → Nat → Nat
| 0, r => if r=0 then 1 else 0
| n+1, 0 => (1 <<< (1 <<< (n+1))) - 1
| n+1, r+1 =>
  let a := tab m n (r+1)
  let b := if ((m >>> n) &&& 1) == 1 then tab m n r else a
  a ||| (b <<< (1 <<< n))


def column (D a : Nat) := D >>> (27*(a%12)) &&& 134217727
def getPair (D u i j : Nat) :=
  let h := column D (u &&& 15)
  let k := column D (u >>> 4)
  let a := h &&& k
  if (h != k) && a.testBit i && a.testBit j then a else 0
def key (code i j : Nat) := (code >>> (4*i*(i-1)+8*j)) &&& 255
def star (D u i j : Nat) :=
  if u == 0 then 0 else tab (getPair D u i j) j 1
def glue (j x y : Nat) := x ||| ((x ||| y) <<< (1 <<< j))
def pairBits (D code i : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => glue j (pairBits D code i j) (star D (key code i j) i j)
def allBits (D code : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => glue i (allBits D code i) (pairBits D code i i)
def pos (Y j : Nat) := Y >>> (29*j) &&& 268435455
def segment (Y : Nat) : Nat → Nat → Nat
 | 0, _ => 1
 | d+1, j =>
   let q := j+(1<<<d)
   let r := pos Y q
   let l := pos Y j
   let a := segment Y d j
   if r<l then a else a ||| (segment Y d q <<< (r-l))
def totalMask (Y d : Nat) := segment Y d 0 <<< pos Y 0
def proof (n D code d Y r : Nat) :=
 let ok := tab 134217727 n r
 ok &&& (allBits D code n ||| totalMask Y d) == ok

structure Instance where
  rows : List Nat
  D : Nat
  code : Nat
  d : Nat
  high : Nat
  extra : Bool
  m : Nat
  both : Nat

def names (D : Nat) := (List.range 12).map (column D)
def valid (p : Instance) :=
  let H := p.rows
  let D := names p.D
  decide (H.length=27) && decide H.Nodup && H.all (fun u => decide (u < 2^12)) &&
  decide (D.length=12) && (List.range 27).all (fun a => (List.range 12).all fun j =>
    (D.getD j 0).testBit a == (H.getD a 0).testBit j)
def complete (p : Instance) :=
  valid p && proof 27 p.D p.code p.d p.high 12 &&
    (!p.extra || proof 27 p.D p.code p.m p.both 11)

end Mark28
