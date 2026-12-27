import WidePackGrid
open F5 (Bucket Bins)
open G30 (strip has3 conflicts)
namespace Wider
set_option maxHeartbeats 2500000
variable {L K D : Bucket}
def A (p : ℕ × ℕ) := p.1 &&& p.2
def witness (z : ℕ) (p : ℕ × ℕ) := A p &&& z

theorem oneHit {I : List (ℕ × ℕ)} (a : ∀ p ∈ I, A p<b) (z : ℕ) (hz : z<b) :
    hit (pack I A) (unit I.length) (unit I.length*(b-1)) z =
    pack I (fun p => if has3 (witness z p) then b else 0) := by
  have sm (p) (_ : p ∈ I) : witness z p < b := Nat.and_le_right.trans_lt hz
  have u (p) (hp : p ∈ I) : strip (witness z p) < b :=
    Nat.and_le_left.trans_lt (sm p hp)
  have t (p) (hp : p ∈ I) : strip (strip (witness z p)) < b :=
    Nat.and_le_left.trans_lt (u p hp)
  have v : pack I A &&& (unit I.length*z) = pack I (witness z) := by
    rw [← packUnit]
    exact packAnd (fun p m => (a _ m).trans (by decide : b<base))
      (fun _ _ => hz.trans (by decide : b<base))
  simp only [hit,v]
  rw [peeling sm,peeling u,flagOk t]
  simp only [has3,decide_eq_true_eq]

def status (D : Bucket) (p : ℕ × ℕ) := if conflicts D p.1 p.2 then b else 0
theorem lowStatus (D : Bucket) (p : ℕ × ℕ) : status D p < base := by
  unfold status; split <;> decide

theorem foldHits {I : List (ℕ × ℕ)} (a : ∀ p ∈ I, A p<b) (h : ∀ z ∈ D, z<b) :
    D.foldr (fun z v => hit (pack I A) (unit I.length) (unit I.length*(b-1)) z ||| v) 0 =
      pack I (status D) := by
  induction D with
  | nil =>
    rw [List.foldr_nil,show status [] = (fun _ => 0) by funext p;simp [status,conflicts],packUnit,Nat.mul_zero]
  | cons x xs ih =>
    have v := h x (by simp)
    rw [List.foldr_cons,oneHit a x v,ih (fun z mz => h z (by simp [mz]))]
    rw [packOr (fun p _ => show (if has3 (witness x p) then b else 0)<base by split <;> decide)
      (fun _ _ => lowStatus _ _)]
    apply packCongr
    intro i _
    simp only [status,conflicts,List.any_cons,witness,A]
    by_cases hx : has3 (i.1 &&& i.2 &&& x) = true <;>
      by_cases hy : xs.any (fun z => has3 (i.1 &&& i.2 &&& z)) = true <;>
        simp only [Bool.or_eq_true,hx,hy] <;> simp_all only [Bool.not_eq_true,if_false,if_true,Bool.false_eq_true,or_self,false_or,true_or,or_true,Nat.or_zero,Nat.zero_or,Nat.or_self]

theorem gridSound (l : ∀ x ∈ L, x < b) (k : ∀ x ∈ K, x < b) (h : ∀ z ∈ D, z<b)
    (v : allHit D L K) (x) (mx : x ∈ L) (y) (my : y ∈ K) : conflicts D x y := by
  have u (p) (mp : p ∈ board L K) : A p<b := by
    obtain ⟨i,j⟩ := p
    exact Nat.and_le_left.trans_lt (l i (boardMem.mp mp).1)
  simp only [allHit,beq_iff_eq,gridOk _ _ l k,← dims] at v
  have eq : pack (board L K) (status D)=pack (board L K) (fun _ => b) :=
    (foldHits u h).symm.trans (v.trans (packUnit _ _).symm)
  have z : status D (x,y) = b := unpack (fun _ _ => lowStatus _ _) (fun _ _ => by decide) eq _ (boardMem.mpr ⟨mx,my⟩)
  unfold status at z
  split at z
  next g => exact g
  contradiction
#print axioms gridSound
end Wider
