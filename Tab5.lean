import Colors5
open Finset Z R2
namespace F5
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

def pop (v : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => pop v k + ((v >>> k) &&& 1)

/-- At position x in this bitmap, test whether x and m share at least r of the low n bits. -/
def tab (m : ℕ) : ℕ → ℕ → ℕ
| 0, r => if r=0 then 1 else 0
| n+1, 0 => (1 <<< (1 <<< (n+1))) - 1
| n+1, r+1 =>
  let a := tab m n (r+1)
  let b := if ((m >>> n) &&& 1) == 1 then tab m n r else a
  a ||| (b <<< (1 <<< n))

def poisons (D : Bucket) : Bucket :=
  D.flatMap fun a => (D.filter (fun b => a < b)).map (fun b => a &&& b)

def block (m hi : ℕ) := tab m 17 (3 - pop ((m >>> 17) &&& hi) 11)
def bitmap (T : Bucket) (hi : ℕ) : ℕ :=
  T.foldr (fun m v => block m hi ||| v) 0
def entries (Y : Bucket) (hi : ℕ) : ℕ :=
  Y.foldr (fun y a => if y >>> 17 == hi then (1 <<< (y &&& 131071)) ||| a else a) 0
def screen (D : Bucket) (G : Bins) (hi : ℕ) : Bool :=
  let P := tab 131071 17 (12 - pop hi 11)
  let C := bitmap (poisons D) hi ||| entries G.flatten hi
  P &&& C == P
def rowSet (D : Bucket) (G : Bins) (i n : ℕ) := (List.range n).all fun j => screen D G (i+j)
end F5
