import Affine
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

set_option maxHeartbeats 2000000
def avoid (X : Finset α) (L : Finset ι) (B : ι → Finset α) (x : α) :=
    insert x (X \ (L.filter (x ∈ B ·)).biUnion B)

theorem missed (h : Pack X I B) (hx : X.card=12) {L : Finset ι}
    (ls : L ⊆ I) (lc : L.card=9) (four : ∀ i ∈ L, (B i).card=4)
    (lin : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)
    (x : α) (mx : x ∈ X) :
    (avoid X L B x).card=3 ∧ ∀ j ∈ L, (avoid X L B x ∩ B j).card ≤ 1 := by
  let J := L.filter (x ∈ B ·)
  have a := linkCount h hx ls lc four lin
  have jc : J.card=3 := a.1 x mx
  let U i := (B i).erase x
  have dis : (↑J : Set ι).PairwiseDisjoint U := by
    intro i mi j mj ne
    have p := mem_filter.mp (show i ∈ J from mi)
    have q := mem_filter.mp (show j ∈ J from mj)
    apply disjoint_left.mpr
    intro y yi yj
    exact (mem_erase.mp yi).1 ((card_le_one.mp (lin _ p.1 _ q.1 ne)) y
      (mem_inter.mpr ⟨(mem_erase.mp yi).2,(mem_erase.mp yj).2⟩) x (mem_inter.mpr ⟨p.2,q.2⟩))
  have sub : J.biUnion U ⊆ X := biUnion_subset.mpr fun i mi =>
    (erase_subset _ _).trans (h.sub i (ls (mem_filter.mp mi).1))
  have z : avoid X L B x = X \ J.biUnion U := by
    ext y
    by_cases hy : y=x
    · subst y
      simp [avoid,U,mx]
    · simp [avoid,U,J,hy]
  rw [z]
  constructor
  · rw [card_sdiff_of_subset sub,card_biUnion dis,hx]
    have q : ∑ i ∈ J, (U i).card = J.card*3 := by
      apply sum_eq_card_nsmul
      intro i mi;obtain ⟨fi,gi⟩ := mem_filter.mp mi
      unfold U
      rw [card_erase_of_mem gi,four i fi]
    omega
  intro j mj
  by_cases y : x ∈ B j
  · apply card_le_one.mpr
    have eq (v) (mv : v ∈ (X \ J.biUnion U) ∩ B j) : v=x := by
      by_contra ne
      exact (mem_sdiff.mp (mem_inter.mp mv).1).2 (mem_biUnion.mpr
        ⟨j,mem_filter.mpr ⟨mj,y⟩,mem_erase.mpr ⟨ne,(mem_inter.mp mv).2⟩⟩)
    exact fun v mv u mu => (eq v mv).trans (eq u mu).symm
  let D (i : ι) := U i ∩ B j
  have d : (↑J : Set ι).PairwiseDisjoint D := fun i mi k mk ne =>
    (dis mi mk ne).mono inter_subset_left inter_subset_left
  have e : J.biUnion D ⊆ B j ∩ J.biUnion U := by
    intro v mv
    obtain ⟨i,mi,r⟩ := mem_biUnion.mp mv
    exact mem_inter.mpr ⟨(mem_inter.mp r).2,mem_biUnion.mpr ⟨i,mi,(mem_inter.mp r).1⟩⟩
  have l := card_le_card e
  rw [card_biUnion d] at l
  have w : (∑ i ∈ J, (D i).card) = J.card*1 := by
    apply sum_eq_card_nsmul
    intro i mi
    obtain ⟨p,q⟩ := mem_filter.mp mi
    have t : D i = B i ∩ B j := by
      ext r; simp only [D,U,mem_inter,mem_erase]
      exact ⟨fun o => ⟨o.1.2,o.2⟩, fun o => ⟨⟨ne_of_mem_of_not_mem o.2 y,o.1⟩,o.2⟩⟩
    rw [t];exact a.2 i p j mj (by rintro rfl;contradiction)
  have bound := card_sdiff_add_card_inter (B j) (J.biUnion U)
  rw [four j mj] at bound
  refine (card_le_card (show (X \ J.biUnion U) ∩ B j ⊆ B j \ J.biUnion U by
    intro x m; exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,(mem_sdiff.mp (mem_inter.mp m).1).2⟩)).trans ?_
  omega
end Z
