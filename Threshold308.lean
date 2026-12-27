import Example308
open Finset Z R2
namespace Limit28
open G28 (Pt Mat28 Clears)
set_option maxHeartbeats 2300000
variable {A : Mat28}
theorem sumNeighbors (cert : Clears 12 120 16) (f : Free A) (m : 309≤total A)
    (i : Pt) (k : 12≤d A i) : (∑ j ∈ row A i, d (tr A) j) ≤ 10*d A i+11 := by
  have h : cost A i≤9*d A i+11 := by
    by_cases t : d A i=12
    · have := under120 cert f m i t
      omega
    obtain ⟨X,I,B,p,sz,hi,wt,_⟩ := G28.tag A f i
    have u := grow p (u:=128) (show 13 ≤ X.card by omega)
      (fun _ _ g hx => G28.bound13 g hx hi)
    rw [wt,sz] at u
    omega
  have e := sum_congr (s₁:=row A i) (f:=fun j => (out A i j).card + 1)
      (g:=fun j => d (tr A) j) rfl (by
    intro j mj
    exact card_erase_add_one (show i ∈ row (tr A) j by simpa [row,tr] using mj))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at e
  change occ A i (row A i)+d A i=_ at e
  rw [occCost] at e
  omega

def weights : Set ℕ := { t | ∃ M : Mat28, Safe M ∧ (∀ i,11≤d M i) ∧ amount M=t }
theorem sharpRows (cert : Clears 12 120 16) : IsGreatest weights 308 := by
  refine ⟨⟨example28,admissible⟩,?_⟩
  rintro t ⟨M,f,lo,rfl⟩
  rw [size]
  exact (minimum cert (toFree M f) lo).1.le

theorem forceRows (cert : Clears 12 120 16) (M : Mat28) (f : Safe M)
    (m : 309≤amount M) :
    (∃ i, d M i≤10) ∧ (∃ j, d (tr M) j≤10) := by
  rw [size] at m
  have z := toFree M f
  constructor
  · by_contra! bad
    have v := (minimum cert z (by intro i;have := bad i;omega)).1
    omega
  by_contra! bad
  have v := (minimum cert (trFree z) (by intro i;have := bad i;omega)).1
  rw [trTotal] at v
  omega
#print axioms forceRows
#print axioms sharpRows
#print axioms sumNeighbors
end Limit28
