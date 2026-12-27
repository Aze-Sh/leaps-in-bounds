import Init
namespace LinkFast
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

def high (r : Nat) := tab 4095 12 r
def cone (b : Nat) := tab b 12 ((pop b 12 + 4)/2)
def freeze (f : Nat → Nat) (i : Nat) := match i with
| 0 => f 0
| i+1 => f (i+1)
def C (i : Nat) := freeze cone i
def block (i : Nat) := freeze (fun x => tab x 12 3) i
def del (m z : Nat) := m ^^^ (m &&& z)
def yes (m i : Nat) := del m (block i)
def no (m i : Nat) := del m (1 <<< i)

def coating : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, w => C (w &&& 4095) ||| coating t (w >>> 12)

def sealed (m k n w : Nat) :=
  decide (0 < n) && (m &&& high (k+2) == 0) &&
  ((m &&& high (k+1)) &&& coating (n-1) w == m &&& high (k+1))

def left (w : Nat) := (w >>> 32) &&& ((1 <<< ((w >>> 12) &&& 1048575))-1)
def right (w : Nat) := w >>> (32 + ((w >>> 12) &&& 1048575))

/-- A packed decision tree. The two terminal opcodes are covers for E or S.
    The pivot is a twelve-bit block, followed by a twenty-bit subprogram length.
    No well-formedness assumption on the program is necessary for soundness. -/
def test : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | d+1, m, e, s, w =>
    let i := w &&& 4095
    if i == 0 then sealed m 4 e (w >>> 12)
    else if i == 1 then sealed m 3 s (w >>> 12)
    else
      test d (yes m i) (e-(pop i 12-4)) (s-(pop i 12-3)) (left w) &&
      test d (no m i) e s (right w)


end LinkFast
