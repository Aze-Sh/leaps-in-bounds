import Pay30
open Finset Z R2
namespace G30
set_option maxHeartbeats 2000000
theorem liftOne {n : ℕ} {A : Mat n} {i : Fin n} {k w : ℕ} (hk : d A i=k+1)
    (hw : (k+1)*w < k*cost A i) :
    ∃ S ⊆ row A i, S.card=k ∧ w < occ A i S := by
  let J := row A i
  change J.card=k+1 at hk
  obtain ⟨j,mj,mi⟩ := exists_min_image J (fun j => (out A i j).card) (card_pos.mp (by omega))
  have c := sum_le_sum mi
  rw [sum_const,smul_eq_mul,hk] at c
  have ev : ∑ x ∈ J, (out A i x).card = cost A i := occCost A i
  rw [ev] at c
  refine ⟨_,erase_subset j J,(card_erase_of_mem mj).trans (by omega),?_⟩
  have r := add_sum_erase J (fun x => (out A i x).card) mj
  rw [ev] at r
  unfold occ
  by_contra! q
  nlinarith

variable {A : M}
theorem max13 (f : Free A) (m : total A=350) (i : V) : d A i ≤ 13 := by
  by_contra! big
  have k : d A i=14 := by
    by_contra ne
    exact ((coarse A (by decide) (by decide) f i (Or.inr big)).2 ne).ne (dueEq f m i)
  have e := one f m i
  unfold bill money R2.b at e
  rw [k] at e
  obtain ⟨S,sub,cs,t⟩ := liftOne (k:=13) (w:=136) k (by omega)
  have u := no137 f (by omega) (i:=i) k.le sub cs
  omega

theorem min11 (f : Free A) (m : total A=350) (i : V) : 11 ≤ d A i := by
  by_contra! bad
  have k : d A i=10 := by have := min10 f m i; omega
  have e := one f m i
  unfold bill money R2.b at e
  rw [k] at e
  have w : cost A i=115 := by omega
  let B j := row A i ∩ row A j
  let I := univ.erase i
  have c : I.card=29 := by simp [I]
  have small (j) (mj : j ∈ I) : (B j).card ≤ 4 :=
    nearLow f ⟨k,w.ge⟩ _ (mem_erase.mp mj).1
  have mass : ∑ j ∈ I, (B j).card=115 := w
  have h : ∃ t ∈ I, (B t).card < 4 := by
    by_contra! neg
    have v := sum_le_sum neg
    rw [sum_const,smul_eq_mul,c,mass] at v
    omega
  obtain ⟨t,mt,tiny⟩ := h
  have rest (j) (mj : j ∈ I) (ne : j ≠ t) : (B j).card=4 := by
    have q := sum_le_card_nsmul ((I.erase t).erase j) (fun v => (B v).card) 4
      (fun v mv => small _ (mem_erase.mp (mem_erase.mp mv).2).2)
    have j0 := mem_erase.mpr ⟨ne,mj⟩
    rw [smul_eq_mul,card_erase_of_mem j0,card_erase_of_mem mt,c] at q
    rw [← add_sum_erase _ _ mt,← add_sum_erase _ _ j0] at mass
    have l := small j mj
    omega
  let K := (row A i).filter fun j => d (tr A) j=13
  have all := trFree f
  have mm := (trTotal A).trans m
  have b : 5 ≤ K.card := by
    have u := sum_le_sum (s:=row A i) (f:=fun j => (out A i j).card)
      (g:=fun j => 11 + if d (tr A) j=13 then 1 else 0) (by
        intro j mj
        have top := max13 all mm j
        have eq : (out A i j).card+1=d (tr A) j :=
          card_erase_add_one (show i ∈ row (tr A) j by simpa [row,tr] using mj)
        split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,show (row A i).card=10 from k] at u
    change occ A i (row A i) ≤ 10*11 + K.card at u
    rw [occCost,w] at u
    omega
  obtain ⟨x,mx,outside⟩ := exists_mem_notMem_of_card_lt_card (show (B t).card<K.card by omega)
  obtain ⟨hit,hi⟩ := mem_filter.mp mx
  have bound := (around f k hit (by
    intro y my
    obtain ⟨ne,inc⟩ := mem_erase.mp my
    apply rest y (mem_erase.mpr ⟨ne,mem_univ _⟩)
    rintro rfl
    exact outside (mem_inter.mpr ⟨hit,by simpa [row,tr] using inc⟩))).2 hi
  have z := one all mm x
  unfold bill money R2.b at z
  rw [hi] at z
  omega
#print axioms min11
end G30
