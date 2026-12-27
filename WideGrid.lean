import Transport30
open F5 (Bucket Bins)
namespace Wider
def b := 536870912
def base := 1073741824
def stack (m : ℕ) : List ℕ → ℕ
| [] => 0
| x::xs => x + (stack m xs <<< (30*m))
def unit (n : ℕ) := ((1 <<< (30*n))-1)/(base-1)
def stripe (a n : ℕ) := a * unit n
def oneGrid (L : Bucket) := stack 1 L
def common (L K : Bucket) :=
  let m := K.length
  let u := unit m
  (stack m L * u) &&& (stack m (List.replicate L.length (oneGrid K)))
def reduce (x w : ℕ) := x &&& (x + w)
def hit (g mid low z : ℕ) :=
  let t := g &&& (mid*z)
  (reduce (reduce t low) low + low) &&& (mid*b)
def allHit (D L K : Bucket) : Bool :=
  let g := common L K
  let mid := unit (L.length*K.length)
  (D.foldr (fun z v => hit g mid (mid*(b-1)) z ||| v) 0 == mid*b)
end Wider
