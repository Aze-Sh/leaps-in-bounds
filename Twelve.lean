import Ten
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem small5 (h : Pack X I B) (k : X.card ≤ 12)
    (s : ∀ i ∈ I, (B i).card ≤ 5) :
    weight I B ≤ I.card*4 + X.card ∧
    (I.card*4 + X.card ≤ weight I B → ∀ i ∈ I, 4 ≤ (B i).card) := by
  let P := I.filter (fun i => (B i).card = 5)
  have u := fiveBound (restrictPack h (show P ⊆ I from filter_subset _ _)) k
    (fun i mi => (mem_filter.mp mi).2)
  let g i := 4 + if (B i).card = 5 then 1 else 0
  have eq : I.card*4 + P.card = ∑ i ∈ I, g i := by
    unfold P g
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_filter]
  have l (i) (mi : i ∈ I) : (B i).card ≤ g i := by
    have := s i mi
    unfold g
    split <;> omega
  unfold weight
  constructor
  · have := sum_le_sum l
    omega
  intro e i mi
  by_contra! bad
  have v := sum_lt_sum l ⟨i,mi,show (B i).card < g i by unfold g; omega⟩
  omega

theorem special (h : Pack X I B) {S T : Finset α} (ss : S ⊆ X) (tt : T ⊆ X \ S)
    (sc : S.card = 6) (tc : 5 ≤ T.card) (xc : X.card=12)
    (lim : ∀ i ∈ I, (B i ∩ S).card ≤ 2 ∧ (B i ∩ T).card ≤ 2) :
    weight I B ≤ I.card*4+7 := by
  let J := I.filter fun i => 5 ≤ (B i).card
  let R := (X \ S) \ T
  have rc : R.card ≤ 1 := by
    unfold R
    rw [card_sdiff_of_subset tt,card_sdiff_of_subset ss]; omega
  have facts (i) (mi : i ∈ I) :
      (B i).card ≤ 5 ∧ (5 ≤ (B i).card →
      (B i ∩ S).card = 2 ∧ (B i ∩ T).card = 2 ∧ R ⊆ B i ∧ R.card = 1) := by
    obtain ⟨l,r⟩ := lim i mi
    have a := card_sdiff_add_card_inter (B i) S
    have b := card_sdiff_add_card_inter (B i \ S) T
    rw [show (B i \ S) ∩ T = B i ∩ T by
      ext x; simp only [mem_inter,mem_sdiff]; exact ⟨fun e => ⟨e.1.1,e.2⟩,
        fun e => ⟨⟨e.1,(mem_sdiff.mp (tt e.2)).2⟩,e.2⟩⟩] at b
    have sub : ((B i \ S) \ T) ⊆ R := sdiff_subset_sdiff (sdiff_subset_sdiff (h.sub i mi) (Subset.refl _)) (Subset.refl _)
    have := card_le_card sub
    refine ⟨by omega,fun e => ⟨by omega,by omega,?_,by omega⟩⟩
    rw [← eq_of_subset_of_card_le sub (by omega)]
    exact sdiff_subset.trans sdiff_subset
  have jcard : J.card ≤ 7 := by
    by_cases j0 : J.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp j0]
    obtain ⟨j,mj⟩ := j0
    have ju (i) (mi : i ∈ J) := (facts i (mem_filter.mp mi).1).2 (mem_filter.mp mi).2
    have r1 := (ju j mj).2.2.2
    have t5 : T.card = 5 := by
      unfold R at r1
      rw [card_sdiff_of_subset tt,card_sdiff_of_subset ss] at r1; omega
    obtain ⟨x,mx⟩ := card_pos.mp (show R.card > 0 by omega)
    let U (i : ι) := (B i ∩ S) ×ˢ (B i ∩ T)
    have dis : (J : Set ι).PairwiseDisjoint U := by
      intro i mi j mj ne
      apply disjoint_left.mpr
      rintro ⟨y,z⟩ a b
      simp only [U,mem_product,mem_inter] at a b
      have s1 : ({x,y,z} : Finset α) ⊆ B i ∩ B j := by
        simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
        exact ⟨⟨(ju i mi).2.2.1 mx,(ju j mj).2.2.1 mx⟩,⟨a.1.1,b.1.1⟩,⟨a.2.1,b.2.1⟩⟩
      have xy : x ≠ y := by rintro rfl; exact (mem_sdiff.mp (mem_sdiff.mp mx).1).2 a.1.2
      have xz : x ≠ z := by rintro rfl; exact (mem_sdiff.mp mx).2 a.2.2
      have yz : y ≠ z := by rintro rfl; exact (mem_sdiff.mp (tt a.2.2)).2 a.1.2
      have l := (card_le_card s1).trans (h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne)
      simp [xy,xz,yz] at l
    have t := card_le_card (show J.biUnion U ⊆ S ×ˢ T by
      apply biUnion_subset.mpr
      intro i _
      exact product_subset_product inter_subset_right inter_subset_right)
    rw [card_biUnion dis,card_product,sc,t5] at t
    have a : (∑ i ∈ J, (U i).card) = J.card*4 := by
      apply sum_eq_card_nsmul
      intro i mi
      rw [show (U i).card = _ from card_product _ _, (ju i mi).1,(ju i mi).2.1]
    omega
  have q := sum_le_sum (s:=I) (f:=fun i => (B i).card) (g:=fun i => 4+if 5 ≤ (B i).card then 1 else 0)
    (by intro i mi; have := (facts i mi).1; split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at q
  exact q.trans (Nat.add_le_add_left jcard _)
end Z
