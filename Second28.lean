import Donors28
open Finset Z R2 D310
namespace Thin310
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
variable {A : M} {i j : P}


theorem neighbors (A : M) (i : P) :
    (∑ j ∈ row A i, d (tr A) j) = cost A i + d A i := by
  have t (j) (mj : j∈row A i) : d (tr A) j=(out A i j).card+1 :=
    (card_erase_add_one (show i∈row (tr A) j by simpa [row,tr] using mj)).symm
  rw [sum_congr rfl t,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← occCost]
  rfl

theorem second (A : M) (i : P) :
    (∑ j ∈ row A i,cost (tr A) j) + (cost A i+d A i) =
    ∑ r, (row A i ∩ row A r).card * d A r := by
  rw [← neighbors,sum_add_distrib.symm]
  calc
    _ = ∑ j ∈ row A i, ∑ r ∈ row (tr A) j,d A r := by
      apply sum_congr rfl
      intro j _
      exact (neighbors (tr A) j).symm
    _ = _ := by
      simp only [row,tr,sum_filter]
      have u (r : P) : (univ.filter (A i · = true)) ∩ (univ.filter (A r · = true))
            = univ.filter (fun j => A i j=true ∧ A r j=true) := by ext; simp
      simp_rw [u,card_filter,sum_mul]
      simp only [ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      by_cases z : A i r=true <;> simp [z]

theorem tiny (f : Free A) (small : d A i≤3) :
    cost A i≤54+(d A i).choose 3 := by
  have h := packRow A f i
  have t := countTriples h
  let J : Finset P := univ.erase i
  have q := sum_le_sum (s:=J) (f:=fun j => (row A i ∩ row A j).card)
    (g:=fun j => 2+(row A i ∩ row A j).card.choose 3) (by
      intro j _
      have n : (row A i ∩ row A j).card≤3 := (card_le_card inter_subset_left).trans small
      generalize (row A i ∩ row A j).card=k at n ⊢
      interval_cases k <;> decide)
  rw [sum_add_distrib,sum_const,smul_eq_mul,show J.card=27 by simp [J]] at q
  exact q.trans (Nat.add_le_add_left t _)

theorem tariff (u : G28.Clears 12 120 16) (f : Free A) (m : total A=311)
    (k : d A i=10) (v : 107≤cost A i) (j : P) (mj : j∈row A i) :
    2*cost (tr A) j≤11*d (tr A) j+106 := by
  have adj : i∈row (tr A) j := by simpa [row,tr] using mj
  have pos : 1≤d (tr A) j := card_pos.mpr ⟨i,adj⟩
  by_cases ge : 13≤d (tr A) j
  · have r := donors (trFree f) j i adj ge k v
    omega
  by_cases twelve : d (tr A) j=12
  · have r := Limit28.under120 u (trFree f) (by rw [trTotal];omega) _ twelve
    omega
  by_cases med : 10≤d (tr A) j
  · have b := nonneg _ (by decide) (by decide) (trFree f) j
    rw [bill,money,R2.b] at b
    generalize d (tr A) j=n at med ge twelve b ⊢
    interval_cases n <;> norm_num at b <;> omega
  by_cases small : d (tr A) j≤3
  · have t := tiny (trFree f) small
    generalize d (tr A) j=n at pos small t ⊢
    have bd : 2 * (54+n.choose 3) ≤ 11*n+106 := by interval_cases n <;> decide
    omega
  have t := smallK (packRow _ (trFree f) j) (show (row (tr A) j).card≤9 by change d (tr A) j ≤ 9;omega)
  rw [show (univ.erase j).card=27 by simp] at t
  change 3*cost (tr A) j ≤ (d (tr A) j).choose 3+27*8 at t
  generalize d (tr A) j=n at small med t ⊢
  have bd : 2*((n.choose 3+27*8)/3) ≤ 11*n+106 := by interval_cases n <;> decide
  omega

#print axioms second
#print axioms tariff
end Thin310
