import R2Global
open Finset Z
namespace R2
set_option maxHeartbeats 4000000
variable {n : ℕ}
def delta (a b c : ℕ) (A : Mat n) (i : Fin n) :=
  c*(d A i*(d A i-1))+b - (c*cost A i + a*d A i)

theorem accounting (A : Mat n) (hf : Free A) {a b c} (cap : Bound n a b c) :
    (∑ i, delta a b c A i) + (∑ i, delta a b c (tr A) i) + 2*a*total A = 2*n*b := by
  have side' (D : Mat n) (g : Free D) :
      (∑ i, delta a b c D i) + (c * ∑ i, cost D i) + a*total D =
        c*(∑ i, cost (tr D) i) + n*b := by
    have eq (i) : delta a b c D i + c*cost D i + a*d D i = c*(d D i*(d D i-1))+b := by
      have v : a*d D i+c*cost D i ≤ c*(d D i*(d D i-1))+b :=
        cap _ _ _ (packRow D g i) (by simp)
      unfold delta
      omega
    rw [costSum (tr D)]
    have s := sum_congr (s₁:=univ) rfl fun i _ => eq i
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at s
    exact s
  have x := side' _ hf
  have y := side' _ (trFree hf)
  rw [trTotal,show tr (tr A)=A from rfl] at y
  rw [mul_assoc 2 a,mul_assoc 2 n]; omega

theorem nine (A : Mat n) (h : Free A) (J : Finset (Fin n)) (j9 : J.card=9)
    (pair : Finset (Fin n)) (p2 : pair.card=2)
    (inc : ∀ x ∈ J, pair ⊆ row A x) :
    (∑ i ∈ J, d A i) ≤ 18 + (n-2)*2 := by
  have tot : ∑ i ∈ J, d A i = ∑ j, load J (row A) j :=
    (loadTotal (fun _ _ => subset_univ _)).symm
  have lt (j : Fin n) (hj : j ∉ pair) : load J (row A) j ≤ 2 := by
    by_contra! b
    obtain ⟨s,sub,l⟩ := exists_subset_card_eq (show 3 ≤ (J.filter (j ∈ row A ·)).card from b)
    have c : (insert j pair).card=3 := by rw [card_insert_of_notMem hj,p2]
    let r := (Fintype.equivFinOfCardEq (show Fintype.card s=3 by simpa)).symm
    let f := (Fintype.equivFinOfCardEq (show Fintype.card (insert j pair : Finset _) = 3 by rw [Fintype.card_coe]; exact c)).symm
    obtain ⟨x,y,e⟩ := h (fun i => (r i).val) (fun i => (f i).val)
      (fun _ _ eq => r.injective (Subtype.ext eq)) (fun _ _ eq => f.injective (Subtype.ext eq))
    have a := mem_filter.mp (sub (r x).property)
    have g : (f y).val ∈ row A (r x).val := insert_subset a.2 (inc _ a.1) (f y).property
    have := (mem_filter.mp g).2
    simp [e] at this
  rw [tot,← sum_add_sum_compl pair]
  have v := sum_le_card_nsmul pair (load J (row A)) 9 (by
    intro i _;exact (card_le_card (filter_subset _ _)).trans j9.le)
  have w := sum_le_card_nsmul pairᶜ (load J (row A)) 2 (fun i mi => lt i (mem_compl.mp mi))
  rw [smul_eq_mul,p2] at v
  rw [smul_eq_mul,card_compl,Fintype.card_fin,p2] at w
  exact Nat.add_le_add v w

def PairCap (A : Mat n) := ∀ i j, i ≠ j → (row A i ∩ row A j).card ≤ 8

theorem useNine (A : Mat n) (hf : Free A)
    (hu : ∀ J : Finset (Fin n), J.card=9 → 18+(n-2)*2 < ∑ i ∈ J, d A i) : PairCap (tr A) := by
  intro i j ne
  by_contra! b
  obtain ⟨J,sub,l⟩ := exists_subset_card_eq b
  have p := nine A hf J l {i,j} (by simp [ne]) (by
    intro x mx
    have := sub mx
    simp [row,tr] at this
    rw [insert_subset_iff,singleton_subset_iff]; simp [row,this])
  exact (hu J l).not_ge p

theorem bound9 {A : Mat n} (hf : Free A) (lo : 28 ≤ n)
    (up : n ≤ 30) (high : 2*n*b n ≤ 30*total A+60) : PairCap (tr A) := by
  apply useNine A hf
  intro J sz
  have g := accounting _ hf (allBounds n lo up)
  change _ + _ + 2*15*total A = 2*n*b n at g
  have lim (i : Fin n) : 50 ≤ delta 15 (b n) 1 A i + 5*d A i := by
    by_cases w : d A i ≤ 9
    · have v := smallK (packRow A hf i) w
      rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at v
      change 3*cost A i ≤ (d A i).choose 3+(n-1)*8 at v
      unfold delta b
      generalize d A i = k at w v ⊢
      interval_cases k <;> norm_num [Nat.choose] at v ⊢ <;> omega
    omega
  have t := sum_le_sum (s:=J) fun i _ => lim i
  rw [sum_const,smul_eq_mul,sz,sum_add_distrib,← mul_sum] at t
  have v := sum_le_sum_of_subset (f:=delta 15 (b n) 1 A) (subset_univ J)
  unfold R2.b at *
  omega

end R2
