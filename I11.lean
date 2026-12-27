-- Pure Init layer. All decisions are replayed by the Lean kernel.
namespace I11
abbrev Blocks := List Nat
abbrev Palette := List Blocks
def b := 268435456
def base := 536870912
def stack (m : Nat) : Blocks → Nat
| [] => 0
| x::xs => x + (stack m xs <<< (29*m))
def unit (n : Nat) := ((1 <<< (29*n))-1)/(base-1)
def common (L K : Blocks) :=
  let m := K.length
  let u := unit m
  (stack m L * u) &&& (stack m (List.replicate L.length (stack 1 K)))
def reduce (x w : Nat) := x &&& (x + w)
def hit (g mid low z : Nat) :=
  let t := g &&& (mid*z)
  (reduce (reduce t low) low + low) &&& (mid*b)
def allHit (D L K : Blocks) : Bool :=
  let g := common L K
  let mid := unit (L.length*K.length)
  (D.foldr (fun z v => hit g mid (mid*(b-1)) z ||| v) 0 == mid*b)

def pop (v : Nat) : Nat → Nat
| 0 => 0
| k+1 => pop v k + ((v >>> k) &&& 1)

def pix (p i : Nat) := (p >>> (29*i)) &&& (b-1)
def flags (J : Blocks) := J.foldr (fun i u=> (1 <<< (29*i)) ||| u) 0
def counts (C : Palette) := C.foldr (fun J u => flags J + u) 0
def gains (Y : Blocks) := stack 1 (Y.map (fun y=>pop y 28-10))
def active (D : Blocks) (n p r : Nat) :=
  let u := unit n
  let g := p &&& (u*r)
  let h := D.foldr (fun z v=> hit g u (u*(b-1)) z ||| v) 0
  h/b*(base-1)
def paid (D : Blocks) (n p g cap ignore : Nat) (C : Palette) :=
  decide (C.length≤cap) &&
  C.all (fun J=> J.all (fun i=>decide (i<n)) &&
    allHit D (J.map (pix p)) (J.map (pix p))) &&
  ((counts C ||| ignore) == (g ||| ignore))
def target (D : Blocks) (n p g r w : Nat) (C : Palette) :=
  decide (r<b) && decide (w≤16) && paid D n p g (16-w) (active D n p r) C
def rem (D : Blocks) (n p g : Nat) (R : Blocks) (C : Palette) :=
  R.all (fun i=>decide (i<n)) && paid D n p g 16 (flags R*(base-1)) C
def input (D Y : Blocks) (n p g : Nat) :=
  decide (Y.length=n) && (stack 1 Y==p) && (gains Y==g) &&
  Y.all (fun v=>decide (v<b)) && D.all (fun v=>decide (v<b))
-- Each palette index uses a 13-bit field. The certificate checker also
-- verifies i<n, so the compression imposes no assumption about the data.
def words (v : Nat) : Nat → Blocks
| 0 => []
| n+1 => ((v >>> (13*n)) &&& 8191)::words v n

def colors (T : List (Nat × Nat)) := T.map (fun p=> words p.2 p.1)

end I11
