import Rank
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tripleBudget (h : Pack X I B) (S : Finset α) (a b : ℕ) (eq : a+b=3) :
    (∑ i ∈ I, (B i ∩ S).card.choose a * (B i \ S).card.choose b) ≤
    S.card.choose a * (X \ S).card.choose b := by
  let U (i : ι) := powersetCard a (B i ∩ S) ×ˢ powersetCard b (B i \ S)
  have dis : (I : Set ι).PairwiseDisjoint U := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hu hv
    simp only [U,mem_product,mem_powersetCard] at hu hv
    have hh : u ∪ v ⊆ B i ∩ B j := by
      intro x hx
      rcases mem_union.mp hx with H | H
      · exact mem_inter.mpr ⟨(mem_inter.mp (hu.1.1 H)).1,(mem_inter.mp (hv.1.1 H)).1⟩
      · exact mem_inter.mpr ⟨(mem_sdiff.mp (hu.2.1 H)).1,(mem_sdiff.mp (hv.2.1 H)).1⟩
    have hd : Disjoint u v := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hu.2.1 hy)).2 (mem_inter.mp (hu.1.1 hx)).2
    have tt := (card_le_card hh).trans (h.meet i hi j hj ne)
    rw [card_union_of_disjoint hd,hu.1.2,hu.2.2] at tt
    omega
  have sub : I.biUnion U ⊆ powersetCard a S ×ˢ powersetCard b (X \ S) := by
    intro t ht
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp ht
    simp only [U, mem_product, mem_powersetCard] at *
    exact ⟨⟨hi'.1.1.trans inter_subset_right, hi'.1.2⟩,
      ⟨hi'.2.1.trans (sdiff_subset_sdiff (h.sub i hi) (Subset.refl _)),hi'.2.2⟩⟩
  simpa only [card_biUnion dis,U,card_product,card_powersetCard] using card_le_card sub

theorem restrictPack (h : Pack X I B) {J : Finset ι} (sub : J ⊆ I) : Pack X J B :=
  ⟨fun i hi => h.sub i (sub hi), fun i hi j hj => h.meet i (sub hi) j (sub hj)⟩

theorem lin (h : Pack X I B) {S : Finset α} (ss : S ⊆ X)
    (d r p q : ℕ) (extra : ι → ℕ)
    (aux : ∀ i ∈ I, d * (B i).card + extra i ≤ r +
      p * ((B i ∩ S).card * (B i \ S).card.choose 2) + q * (B i \ S).card.choose 3) :
    d * weight I B + ∑ i ∈ I, extra i ≤ I.card*r +
      p * (S.card * (X.card-S.card).choose 2) + q * (X.card-S.card).choose 3 := by
  have a := tripleBudget h S 1 2 rfl
  have b := tripleBudget h S 0 3 rfl
  simp only [Nat.choose_one_right,Nat.choose_zero_right,one_mul,card_sdiff_of_subset ss] at a b
  have s := sum_le_sum aux
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum] at s
  exact s.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left p a) _) (Nat.mul_le_mul_left q b))

theorem heavy (h : Pack X I B) (hx : X.card ≤ 12) (hi : 26 ≤ I.card)
    {i : ι} (mem : i ∈ I) (big : 6 ≤ (B i).card) (out : X.card - (B i).card ≤ 5) :
    14 * weight I B ≤ 14*(B i).card + (I.card-1)*50 +
      3*((B i).card * (X.card-(B i).card).choose 2) + 2*(X.card-(B i).card).choose 3 := by
  have hh := restrictPack h (erase_subset i I)
  have l := lin hh (h.sub i mem) 14 50 3 2 (fun _ => 0) (by
    intro j hj
    have a := h.meet j (mem_erase.mp hj).2 i mem (mem_erase.mp hj).1
    have b := card_le_card (sdiff_subset_sdiff (h.sub j (mem_erase.mp hj).2) (Subset.refl (B i)))
    rw [card_sdiff_of_subset (h.sub i mem)] at b
    have c := card_sdiff_add_card_inter (B j) (B i)
    rw [← c]
    have f := b.trans out
    generalize (B j ∩ B i).card = v at a ⊢
    generalize (B j \ B i).card = w at f ⊢
    interval_cases v <;> interval_cases w <;> decide)
  simp only [sum_const_zero,card_erase_of_mem mem,weight] at l
  unfold weight
  rw [← add_sum_erase _ _ mem]
  omega
end Z
