import LinkChecking
import LinkEvaluator
open F5 Finset
namespace Cross13
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

theorem rawPop (v n : ℕ) : LinkFast.pop v n=pop v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LinkFast.pop,pop,ih]

theorem rawTab (v n k : ℕ) : LinkFast.tab v n k=tab v n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [LinkFast.tab,tab,ih]

theorem rawForce (f : ℕ → ℕ) (i : ℕ) : LinkFast.freeze f i=f i := by
  cases i <;> rfl

theorem rawCoat (t w) : LinkFast.coating t w=coating t w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    simp only [LinkFast.coating,coating,LinkFast.C,rawForce,LinkFast.cone,cone,rawPop,rawTab,ih]

theorem rawSeal (m k n w) : LinkFast.sealed m k n w=sealed m k n w := by
  simp only [LinkFast.sealed,sealed,rawCoat,LinkFast.high,high,rawTab]

theorem rawYes (m i) : LinkFast.yes m i=yes m i := by
  simp only [LinkFast.yes,yes,LinkFast.block,rawForce,LinkFast.del,del,rawTab]

theorem rawTest (d m e s w : ℕ) : LinkFast.test d m e s w=test d m e s w := by
  induction d generalizing m e s w with
  | zero => rfl
  | succ d ih =>
    simp only [LinkFast.test,test,rawSeal,rawYes,rawPop,ih,LinkFast.no,no,LinkFast.del,del,
      LinkFast.left,left,LinkFast.right,right]

theorem fastSound {d m e s w} (t : LinkFast.test d m e s w) : Refuted m e s := by
  rw [rawTest] at t
  exact sound t
#print axioms fastSound
end Cross13
