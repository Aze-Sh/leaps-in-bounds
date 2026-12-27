import Direct28
open F5 (pop Bucket conflicts)
open Even
namespace Limit28
set_option maxHeartbeats 1300000
def prefixChecks (D E : Bucket) (k : ℕ) : List (ℕ × Proof) → Bucket → Bool
  | [],Y => decide (Y=E)
  | (v,t)::w,Y =>
    conflicts D v v && decide (pop v 28-10 ≤ k) &&
    check (v::D) (Y.filter (fun x => !conflicts D v x)) (k-(pop v 28-10)) t &&
    prefixChecks D E k w (Y.filter (· != v))

def attach (r : Proof) : List (ℕ × Proof) → Proof
  | [] => r
  | (v,t)::w => .split v t (attach r w)

theorem usePrefix {D E Y : Bucket} {k} {t : List (ℕ × Proof)} {r : Proof}
    (p : prefixChecks D E k t Y) (q : check D E k r) :
    check D Y k (attach r t) := by
  induction t generalizing Y with
  | nil =>
    have b : Y=E := of_decide_eq_true p
    rw [b,attach]
    exact q
  | cons a l ih =>
    obtain ⟨v,t⟩ := a
    rw [prefixChecks,Bool.and_eq_true] at p
    rw [attach,check,Bool.and_eq_true]
    exact ⟨p.1,ih p.2⟩
#print axioms usePrefix
end Limit28
