import RCCheck
open F5 (Bucket Bins)
open Quick
namespace Ribbon
set_option maxHeartbeats 2100000
def joinBits (m : ℕ) : Bucket → Bucket
  | [] => []
  | [x] => [x]
  | x::y::zs => (x+(y<<<(29*m)))::joinBits m zs

theorem joinCorrect (m : ℕ) (a : Bucket) : stack (2*m) (joinBits m a)=stack m a := by
  induction a using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp [joinBits,stack]
  | cons_cons x y l ih =>
    rw [joinBits,stack,ih,stack,stack]
    simp only [Nat.shiftLeft_eq,show 29*(2*m)=29*m+29*m by omega,pow_add]
    ring

def quickStack : ℕ → ℕ → Bucket → ℕ
  | 0, m, a => stack m a
  | _+1, _, [] => 0
  | _+1, _, [x] => x
  | d+1, m, x::y::a => quickStack d (2*m) (joinBits m (x::y::a))

theorem quickCorrect (d m) (a : Bucket) : quickStack d m a=stack m a := by
  induction d generalizing m a with
  | zero => rfl
  | succ d ih =>
    rcases a with _|⟨x,_|⟨y,a⟩⟩
    · rfl
    · simp [quickStack,stack]
    rw [quickStack,ih,joinCorrect]

def rect (L K : Bucket) :=
  let m := K.length
  let u := unit m
  (quickStack 12 m L * u) &&& (quickStack 12 m (List.replicate L.length (quickStack 12 1 K)))

def passes (D L K : Bucket) : Bool :=
  let g := rect L K
  let mid := unit (L.length*K.length)
  (D.foldr (fun z v => hit g mid (mid*(b-1)) z ||| v) 0 == mid*b)
theorem passSame (D L K : Bucket) : passes D L K = allHit D L K := by
  simp only [passes,rect,quickCorrect,allHit,common,oneGrid]
end Ribbon
