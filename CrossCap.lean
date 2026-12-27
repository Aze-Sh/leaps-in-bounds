import Result
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tripleMix (h : Pack X I B) (s t u : Finset α)
    (a : Disjoint s t) (b : Disjoint s u) (c : Disjoint t u) :
    ∑ i ∈ I, (B i ∩ s).card * ((B i ∩ t).card * (B i ∩ u).card) ≤
       s.card * (t.card * u.card) := by
  let U i := (B i ∩ s) ×ˢ ((B i ∩ t) ×ˢ (B i ∩ u))
  have p : (↑I : Set ι).PairwiseDisjoint U := by
    intro i hi j hj e
    apply disjoint_left.mpr
    rintro ⟨x,y,z⟩ f g
    simp only [U,mem_product,mem_inter] at f g
    have xy : x ≠ y := fun h => disjoint_left.mp a f.1.2 (h.symm ▸ f.2.1.2)
    have xz : x ≠ z := fun h => disjoint_left.mp b f.1.2 (h.symm ▸ f.2.2.2)
    have yz : y ≠ z := fun h => disjoint_left.mp c f.2.1.2 (h.symm ▸ f.2.2.2)
    have sub : ({x,y,z} : Finset α) ⊆ B i ∩ B j := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
      exact ⟨⟨f.1.1,g.1.1⟩,⟨f.2.1.1,g.2.1.1⟩,f.2.2.1,g.2.2.1⟩
    have := (card_le_card sub).trans (h.meet i hi j hj e)
    simp [xy,xz,yz] at this
  have r : I.biUnion U ⊆ s ×ˢ (t ×ˢ u) :=
    biUnion_subset.mpr fun _ _ => product_subset_product inter_subset_right
      (product_subset_product inter_subset_right inter_subset_right)
  simpa only [card_biUnion p,U,card_product] using card_le_card r

theorem no11mixed (h : Pack X I B) {S T : Finset α}
    (s : S.card=6) (t : T.card=6) (dt : Disjoint S T)
    {J : Finset ι} (js : J ⊆ I) (jc : J.card = 11)
    (sizes : ∀ i ∈ J, (B i ∩ S).card=2 ∧ (B i ∩ T).card=3)
    {r v : ι} (hr : r ∈ I) (hv : v ∈ I) (ne : r ≠ v)
    (cr : (B r ∩ T).card=4) (cv : (B v ∩ T).card=4) : False := by
  let Y := T \ B r
  let Z' := T \ B v
  let U := T \ (Y ∪ Z')
  have cy : Y.card=2 := by have p := card_sdiff_add_card_inter T (B r); rw [inter_comm] at p; unfold Y; omega
  have cz : Z'.card=2 := by have p := card_sdiff_add_card_inter T (B v); rw [inter_comm] at p; unfold Z'; omega
  have sub : Y ∪ Z' ⊆ T := union_subset sdiff_subset sdiff_subset
  have low : U.card ≤ 2 := by
    apply le_trans _ (h.meet r hr v hv ne)
    apply card_le_card
    intro x hx
    simp [U,Y,Z'] at hx
    exact mem_inter.mpr ⟨hx.2.1 hx.1,hx.2.2 hx.1⟩
  have yz : Disjoint Y Z' := by
    have e := card_sdiff_of_subset sub
    have := card_union_add_card_inter Y Z'
    unfold U at low
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have cu : U.card=2 := by unfold U;rw [card_sdiff_of_subset sub,card_union_of_disjoint yz,cy,cz,t]
  have yu : Disjoint Y U := disjoint_sdiff_self_right.mono_left subset_union_left
  have zu : Disjoint Z' U := disjoint_sdiff_self_right.mono_left subset_union_right
  have sy : Disjoint S Y := dt.mono_right sdiff_subset
  have sz : Disjoint S Z' := dt.mono_right sdiff_subset
  have a := tripleMix (restrictPack h js) S Y Z' sy sz yz
  have b := tripleMix (restrictPack h js) Y Z' U yz yu zu
  rw [s,cy,cz] at a
  rw [cy,cz,cu] at b
  have e : ∀ i ∈ J, 4 ≤ (B i ∩ S).card*((B i ∩ Y).card*(B i ∩ Z').card) +
      2*((B i ∩ Y).card*((B i ∩ Z').card*(B i ∩ U).card)) := by
    intro i hi
    obtain ⟨c1,c2⟩ := sizes i hi
    have nz (j : ι) (mj : j ∈ I) (cj : (B j ∩ T).card=4) : 1 ≤ (B i ∩ (T \ B j)).card := by
      have ine : i ≠ j := by rintro rfl;omega
      have l := (card_le_card (show (B i ∩ T) ∩ B j ⊆ B i ∩ B j from
        inter_subset_inter inter_subset_left (Subset.refl _))).trans (h.meet i (js hi) j mj ine)
      have k := card_sdiff_add_card_inter (B i ∩ T) (B j)
      rw [show (B i ∩ T) \ B j = B i ∩ (T \ B j) by ext; simp [and_assoc]] at k
      omega
    have l : 1 ≤ (B i ∩ Y).card := nz r hr cr
    have m : 1 ≤ (B i ∩ Z').card := nz v hv cv
    have full : (B i ∩ Y).card+(B i ∩ Z').card+(B i ∩ U).card=3 := by
      rw [← card_union_of_disjoint (yz.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
          ← card_union_of_disjoint ((disjoint_sdiff_self_right : Disjoint (Y ∪ Z') U).mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, show Y ∪ Z' ∪ U = T by unfold U;exact union_sdiff_of_subset sub,c2]
    rw [c1]
    generalize (B i ∩ Y).card = x at full l ⊢
    generalize (B i ∩ Z').card = y at full m ⊢
    generalize (B i ∩ U).card = z at full ⊢
    have dx : x ≤ 2 := by omega
    have dy : y ≤ 2 := by omega
    have dz : z ≤ 1 := by omega
    interval_cases x <;> interval_cases y <;> interval_cases z <;> first | decide | omega
  have q := sum_le_sum e
  rw [sum_const,smul_eq_mul,jc,sum_add_distrib,← mul_sum] at q
  omega
end Z
