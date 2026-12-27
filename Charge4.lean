import Nine4
open Finset Z R2
namespace R4
abbrev M := Z.Mat 27
abbrev V := Fin 27
def p (k : ℕ) :=
  if k ≤ 8 then 1400 else if k=9 then 495 else if k=10 then 42 else
  if k=11 then 0 else if k≤13 then 45 else if k=14 then 180 else if k=15 then 440 else 600

def receipt (A : M) (i : V) := ∑ j ∈ row A i, p (d (tr A) j)
def charge (A : M) (i : V) := d A i * p (d A i)
def Good (A : M) (i : V) :=
    1000 * (15*d A i + cost A i) + charge A i + 667 ≤
      1000 * (d A i*(d A i-1)+164) + receipt A i

theorem refund (A : M) : ∑ i, receipt A i = ∑ j, charge (tr A) j := by
  unfold receipt row
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

theorem enough27 {A : M} (g : ∀ i, Good A i) (h : ∀ i, Good (tr A) i) : total A ≤ 293 := by
  have side (B : M) (t : ∀ i, Good B i) :
      1000*(15*total B + ∑ i, cost B i) + (∑ i, charge B i) + 27*667 ≤
      1000*((∑ i, cost (tr B) i)+27*164) + ∑ i, charge (tr B) i := by
    have s := sum_le_sum (s:=univ) (fun i _ => t i)
    unfold Good at s
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,refund] at s
    rw [costSum (tr B)]
    exact s
  have a := side _ g
  have b := side _ h
  rw [trTotal,show tr (tr A)=A from rfl] at b
  omega

theorem estimates (A : M) (i : V) :
    42*(10*d A i) ≤ 42*cost A i + receipt A i ∧
    ∃ t : ℕ, cost A i ≤ 10*d A i + 2*t ∧ 45*t ≤ receipt A i := by
  let N j := d (tr A) j
  let t j := (N j - 10)/2
  have unit (j : V) : 42*10 ≤ 42*((out A i j).card) + p (N j) ∧
      (j ∈ row A i → (out A i j).card ≤ 10+2*t j) ∧ 45*t j ≤ p (N j) := by
    have l : N j ≤ 27 := (card_le_univ _).trans (by simp)
    have e : N j ≤ (out A i j).card + 1 := by
      unfold out
      by_cases v : i ∈ row (tr A) j
      · exact (card_erase_add_one v).symm.le
      · rw [erase_eq_of_notMem v]
        exact Nat.le_succ _
    have z (mj : j ∈ row A i) : (out A i j).card + 1 = N j :=
      card_erase_add_one (show i ∈ row (tr A) j by simpa [row,tr] using mj)
    unfold t
    generalize N j=k at l e z ⊢
    interval_cases k <;> norm_num [p] <;> grind
  have a := sum_le_sum (s:=row A i) (fun j _ => (unit j).1)
  have b := sum_le_sum (s:=row A i) (fun j mj => (unit j).2.1 mj)
  have c := sum_le_sum (s:=row A i) (fun j _ => (unit j).2.2)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at a
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at b
  rw [← mul_sum] at c
  rw [← occCost]
  unfold occ d
  refine ⟨?_,∑ j ∈ row A i, t j,?_,c⟩
  · unfold receipt d
    unfold N d at a
    omega
  · omega
end R4
