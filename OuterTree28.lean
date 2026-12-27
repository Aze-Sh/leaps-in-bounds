import OuterMasks28
import I11
namespace Mark28
set_option maxRecDepth 180000
set_option maxHeartbeats 290000000
abbrev Bag := List Nat

def witness (n p : Nat) := p &&& (I11.unit n * (I11.b-1)) == p
def fill (n m : Nat) := I11.unit n &&& m == I11.unit n
def cutout (m i : Nat) := m ||| (1 <<< (29*i))
def stable (v : Nat) := match v with
  | 0 => 0
  | n+1 => pop (n+1) 28

def digits (w : Nat) : Nat → Bag
  | 0 => []
  | n+1 => ((w >>> (15*n)) &&& 32767) :: digits w n

def validClass (D : Bag) (p k g : Nat) (J : Bag) :=
  let L := J.map (I11.pix p)
  L.all (fun x => decide (stable x ≤ k+g)) && I11.allHit D L L

/-- Small proof of a weighted upper bound by conflict classes. -/
def certify (D : Bag) (p n k : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, m, _ => fill n m
  | t+1, left, m, code =>
    let g := code &&& 31
    let length := (code >>> 5) &&& 511
    let J := digits (code >>> 14) length
    decide (g≤left) && validClass D p k g J &&
      certify D p n k t (left-g) (m ||| I11.flags J) (code >>> (14+15*length))

def closed (D : Bag) (p n k required m s : Nat) :=
  decide (0 < required) &&
    certify D p n k (s &&& 31) (required-1) m (s >>> 5)

def lhs (w : Nat) := (w >>> 32) &&& ((1 <<< ((w >>> 12) &&& 1048575))-1)
def rhs (w : Nat) := w >>> (32+((w >>> 12) &&& 1048575))

/-- The first bound uses excess over eleven. An unfinished branch may
    instead prove a bound on the excess over ten for all remaining columns. -/
def search (p : Instance) (n m : Nat) :
    Nat → Bag → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | d+1, D, a, b, e, r, w =>
    let key := w &&& 4095
    if key == 0 then closed D p.high n 11 e a (w >>> 12)
    else if key == 1 then p.extra && closed D p.both m 10 r b (w >>> 12)
    else
      let j := key-2
      let x := I11.pix p.high j
      let t := stable x
      search p n m d (x::D)
        (a ||| I11.active D n p.high x)
        (b ||| I11.active D m p.both x)
        (e-(t-11)) (r-(t-10)) (lhs w) &&
      search p n m d D (cutout a j) b e r (rhs w)

def ready (p : Instance) (n m d w : Nat) :=
  witness n p.high && witness m p.both && search p n m d (names p.D) 0 0 4 20 w

end Mark28
