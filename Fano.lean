import Eight
open Finset
namespace Sharp
open Z (Pack load weight)
set_option maxHeartbeats 2000000
variable {X I L : Finset V} {B : V → Finset V}
theorem sixTriples (s : ∀ i ∈ L, B i ⊆ X) (cx : X.card=7) (n : L.card=6)
    (small : ∀ i ∈ L, (B i).card=3) (lin : Linear L B) :
    ∀ i ∈ L, ∀ j ∈ L, i≠j → (B i ∩ B j).Nonempty := by
  intro i mi j mj ne
  by_contra empty
  have dis := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp empty)
  let R := X \ (B i ∪ B j)
  have r : R.card=1 := by
    unfold R
    rw [card_sdiff_of_subset (union_subset (s _ mi) (s _ mj)),card_union_of_disjoint dis,small i mi,small j mj,cx]
  obtain ⟨x,ex⟩ := card_eq_one.mp r
  let J := (L.erase i).erase j
  have ls : J ⊆ L := (erase_subset _ _).trans (erase_subset _ _)
  have k : J.card=4 := by
    unfold J;rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mj⟩),card_erase_of_mem mi,n]
  have hit (v) (mv : v ∈ J) : x ∈ B v := by
    have e := lin v (ls mv) j mj (mem_erase.mp mv).1
    have a := lin v (ls mv) i mi (mem_erase.mp (mem_erase.mp mv).2).1
    by_contra h
    have sub : B v ⊆ (B v ∩ B i) ∪ (B v ∩ B j) := by
      intro y my
      have b : y ∈ B i ∪ B j := by
        by_contra no
        have c : y ∈ R := mem_sdiff.mpr ⟨s v (ls mv) my,no⟩
        rw [ex,mem_singleton] at c
        exact h (c ▸ my)
      exact mem_union.mpr ((mem_union.mp b).imp (fun q => mem_inter.mpr ⟨my,q⟩)
        (fun q => mem_inter.mpr ⟨my,q⟩))
    have := (card_le_card sub).trans (card_union_le _ _)
    have := small v (ls mv)
    omega
  have d : (J : Set V).PairwiseDisjoint (fun i => (B i).erase x) := by
    intro v mv u mu nu
    apply disjoint_left.mpr
    intro y yv yu
    exact (mem_erase.mp yv).1 ((card_le_one.mp (lin _ (ls mv) _ (ls mu) nu)) _
      (mem_inter.mpr ⟨(mem_erase.mp yv).2,(mem_erase.mp yu).2⟩) _ (mem_inter.mpr ⟨hit v mv,hit u mu⟩))
  have c := card_le_card (show J.biUnion (fun i => (B i).erase x) ⊆ X from
    biUnion_subset.mpr (fun v mv => (erase_subset _ _).trans (s _ (ls mv))))
  rw [card_biUnion d,cx] at c
  have a : ∑ v ∈ J, ((B v).erase x).card=J.card*2 := by
    apply sum_eq_card_nsmul
    intro v mv
    rw [card_erase_of_mem (hit v mv),small v (ls mv)]
  omega
end Sharp