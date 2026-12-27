import SC329
namespace M329
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

/-- Concatenation of two packed lists is a shift by the number of lanes on the left. -/
theorem stackAppend (m : Nat) (X Y : Bag) :
    I11.stack m (X++Y) = I11.stack m X + (I11.stack m Y <<< (29*m*X.length)) := by
  induction X with
  | nil => simp [I11.stack,Nat.shiftLeft_eq]
  | cons x xs ih =>
    rw [List.cons_append,I11.stack,I11.stack,ih,List.length_cons]
    simp only [Nat.shiftLeft_eq,Nat.mul_succ,Nat.pow_add,Nat.add_mul,
      Nat.mul_assoc,Nat.add_assoc]

/-- Compute the very wide rows of a conflict grid by balanced concatenation.
    This avoids retaining thousands of successive prefixes in the kernel. -/
def compact (m : Nat) : Nat → Bag → Nat
  | 0, L => I11.stack m L
  | d+1, L =>
    if L.length≤4 then I11.stack m L
    else
      let a := L.take (L.length/2)
      let c := L.drop (L.length/2)
      compact m d a + (compact m d c <<< (29*m*a.length))

theorem compact_ok (m d : Nat) (L : Bag) : compact m d L=I11.stack m L := by
  induction d generalizing L with
  | zero => rfl
  | succ d ih =>
    rw [compact]
    split
    · rfl
    · simp only [ih,←stackAppend,List.take_append_drop]

def commonFast (L K : Bag) :=
  let m := K.length
  let u := I11.unit m
  (compact m 10 L * u) &&& (compact m 10 (List.replicate L.length (compact 1 10 K)))

def fastHit (D L K : Bag) : Bool :=
  let g := commonFast L K
  let mid := I11.unit (L.length*K.length)
  (D.foldr (fun z v => I11.hit g mid (mid*(I11.b-1)) z ||| v) 0 == mid*I11.b)

theorem fastHit_ok (D L K : Bag) : fastHit D L K=I11.allHit D L K := by
  simp only [fastHit,I11.allHit,I11.common,commonFast,compact_ok]

def fastClass (D : Bag) (p k g : Nat) (J : Bag) :=
  let L := J.map (I11.pix p)
  L.all (fun x => decide (stable x ≤ k+g)) && fastHit D L L

def fastCert (D : Bag) (p n k : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, m, _ => fill n m
  | t+1, left, m, code =>
    let g := code &&& 31
    let length := (code >>> 5) &&& 32767
    let J := digits (code >>> 20) length
    decide (g≤left) && fastClass D p k g J &&
      fastCert D p n k t (left-g) (m ||| I11.flags J) (code >>> (20+15*length))

theorem fastCert_ok (D : Bag) (p n k t a b w : Nat) :
    fastCert D p n k t a b w = certify D p n k t a b w := by
  induction t generalizing a b w with
  | zero => rfl
  | succ d ih => simp only [fastCert,certify,fastClass,validClass,fastHit_ok,ih]

def fastClosed (D : Bag) (p n k required m s : Nat) :=
  decide (0 < required) &&
    fastCert D p n k (s &&& 31) (required-1) m (s >>> 5)

def fastEval (p : Instance) (n m : Nat) (s : Query) (w : Nat) :=
  let key := w &&& 65535
  if key == 0 then fastClosed s.used p.high n 11 s.target s.upper (w >>> 16)
  else if key == 1 then p.extra && fastClosed s.used p.both m 10 s.total s.lower (w >>> 16)
  else false

theorem fastLeaf {p : Instance} {n m : Nat} {s : Query}
    (w : Nat) (ok : fastEval p n m s w=true) : Closed p n m s := by
  apply Closed.checked 1 w
  simp only [fastEval,fastClosed,fastCert_ok] at ok
  simp only [evaluate,search,closed,Bool.false_and]
  exact ok
#print axioms fastLeaf
end M329
