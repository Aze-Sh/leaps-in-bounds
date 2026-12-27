import Init
namespace C29Fast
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

def high (r : Nat) := tab 2047 11 r
def cone (b : Nat) := tab b 11 ((pop b 11 + 4)/2)
def freeze (f : Nat → Nat) (i : Nat) := match i with
| 0 => f 0
| i+1 => f (i+1)
def C (i : Nat) := freeze cone i
def block (i : Nat) := freeze (fun x => tab x 11 3) i
def del (m z : Nat) := m ^^^ (m &&& z)
def yes (m i : Nat) := del m (block i)
def no (m i : Nat) := del m (1 <<< i)

def coating : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, w => C (w &&& 4095) ||| coating t (w >>> 12)

def left (w : Nat) := (w >>> 32) &&& ((1 <<< ((w >>> 12) &&& 1048575))-1)
def right (w : Nat) := w >>> (32 + ((w >>> 12) &&& 1048575))

end C29Fast
