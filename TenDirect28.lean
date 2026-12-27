import Second28
open Finset Z R2 D310
namespace Thin310
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
variable {A : M} {i j : P}


/-- A row of degree ten with projected weight 108 would have a constant
    intersection of four with every other row. Its second moment is too large. -/
theorem tenDirect (u : G28.Clears 12 120 16) (f : Free A) (m : total A=311)
    (k : d A i=10) : cost A i≤107 := by
  by_contra! too
  have v : cost A i=108 := by
    have h := nonneg A (by decide) (by decide) f i
    rw [bill,money,R2.b,k] at h
    omega
  let J := univ.erase i
  have every : ∀ r ∈ J,(row A i ∩ row A r).card=4 := by
    apply (sum_eq_sum_iff_of_le (s:=J) (f:= fun r => (row A i ∩ row A r).card) (g:=fun _ => 4)
      (fun r mr => belowFour f k (by omega) r (mem_erase.mp mr).1)).mp
    rw [sum_const,smul_eq_mul,show J.card=27 by simp [J]]
    exact v
  have b := sum_le_sum (s:=row A i) (tariff u f m k (by omega))
  rw [← mul_sum,sum_add_distrib,← mul_sum,neighbors,v,k,sum_const,smul_eq_mul,
    show (row A i).card=10 from k] at b
  have upper : (∑ j ∈ row A i,cost (tr A) j)≤1179 := by omega
  have q := second A i
  have lo := sum_erase_add (univ : Finset P) (d A) (mem_univ i)
  rw [show (∑ j,d A j)=311 from m,k] at lo
  have low : (∑ j∈J,d A j)=301 := by unfold J;omega
  have off : (∑ r ∈ J,(row A i ∩ row A r).card*d A r) = 4*301 := by
    rw [sum_congr rfl (g:=fun r => 4*d A r) (fun r mr => by rw [every r mr]),←mul_sum,low]
  have rhs := sum_erase_add (univ : Finset P)
    (fun r => (row A i ∩ row A r).card*d A r) (mem_univ i)
  change (∑ r∈J,(row A i ∩ row A r).card*d A r) + _ = _ at rhs
  rw [off,inter_self,k,show (row A i).card=10 from k] at rhs
  rw [← rhs,v,k] at q
  omega

theorem reduced
    (u : G28.Clears 12 120 16)
    (eleven : ∀ A : M,Free A → total A=311 → ∀ i,d A i=11 →
      (∀ j∈row A i,8≤d (tr A) j) → cost A i≤112)
    (twelve : ∀ A : M,Free A → total A=311 → ∀ i,d A i=12 → cost A i≤118) :
    D310.Certificates := by
  intro B f m
  exact ⟨fun _ k => tenDirect u f m k, eleven B f m,twelve B f m⟩
#print axioms tenDirect
#print axioms reduced
end Thin310
