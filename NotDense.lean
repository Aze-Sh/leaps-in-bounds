import Dense
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

set_option maxHeartbeats 4000000
theorem notDense (h : Pack X I B) (hx : X.card=13)
    (sz : I.card=28 ∨ I.card=29) (w : weight I B=I.card*4+21)
    (l : ∀ x ∈ X, 10 ≤ load I B x) : False := by
  have small := denseSmall h hx sz w l
  obtain ⟨x,mx,min⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have lo := sum_le_sum min
  rw [sum_const,smul_eq_mul,hx,loadTotal h.sub] at lo
  have m : load I B x=10 := by have := l x mx;omega
  let Y := X.erase x
  have yc : Y.card=12 := by unfold Y;rw [card_erase_of_mem mx,hx]
  let A (i : ι) := (B i).erase x
  have ph0 : Pack Y I A := packDelete h x
  have smallA (i) (mi : i ∈ I) : (A i).card ≤ 5 := (card_le_card (erase_subset _ _)).trans (small i mi)
  have we : weight I A = I.card*4+11 := by
    have t := weightErase x I B
    unfold A; omega
  let J := I.filter (x ∈ B ·)
  change J.card = 10 at m
  have ph := restrictPack h (show J ⊆ I from filter_subset _ _)
  let F (y : α) := J.filter (y ∈ A ·)
  have d : (↑(X.erase x) : Set α).PairwiseDisjoint (fun y => powersetCard 2 (F y)) := by
    intro y my z mz yn
    apply disjoint_left.mpr
    intro u hy hz
    have v := mem_powersetCard.mp hy
    obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp (show 1 < u.card by omega)
    have inc (k) (mk : k ∈ u) : ({x,y,z} : Finset α) ⊆ B k := by
      have ly := mem_filter.mp (v.1 mk)
      have lz := mem_filter.mp ((mem_powersetCard.mp hz).1 mk)
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_filter.mp ly.1).2, (mem_erase.mp ly.2).2,(mem_erase.mp lz.2).2⟩
    have e := (card_le_card (subset_inter (inc i mi) (inc j mj))).trans
      (ph.meet i (mem_filter.mp (v.1 mi)).1 j (mem_filter.mp (v.1 mj)).1 ij)
    simp [(mem_erase.mp my).1.symm,(mem_erase.mp mz).1.symm,yn] at e
  have u := card_le_card (show (X.erase x).biUnion (fun y => powersetCard 2 (F y)) ⊆ J.powersetCard 2 by
    apply biUnion_subset.mpr
    intro y _ a ha
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans (filter_subset _ _),(mem_powersetCard.mp ha).2⟩)
  rw [card_biUnion d,card_powersetCard,m] at u
  simp only [card_powersetCard] at u
  have v := sum_le_sum (s:=X.erase x) (f:=fun y => 3*(F y).card) (g:=fun y => (F y).card.choose 2+6)
    (by intro y _; have a := (card_le_card (show F y ⊆ J from filter_subset _ _)).trans m.le
        generalize (F y).card = k at a ⊢
        interval_cases k <;> decide)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem mx,hx] at v
  have hh : ∑ y ∈ X.erase x, (F y).card = weight J A := loadTotal (packDelete ph x).sub
  rw [hh] at v
  norm_num [Nat.choose] at u

  have le : weight J A ≤ 39 := by omega
  let P := I.filter (fun i => (A i).card=5)
  have pc : P.card ≤ 12 := (fiveBound (restrictPack ph0 (show P ⊆ I from filter_subset _ _))
    yc.le (fun i mi => (mem_filter.mp mi).2)).trans yc.le
  let excess i := 4 - (A i).card
  have sumdef : weight I A + (∑ i ∈ I, excess i) = I.card*4+P.card := by
    unfold weight P
    rw [← sum_add_distrib,card_filter,← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    have := smallA i mi
    unfold excess
    split <;> omega
  have bad : ∃ i ∈ J, (A i).card < 4 := by
    by_contra! l0
    have b := sum_le_sum l0
    rw [sum_const,smul_eq_mul,m] at b
    unfold weight at *
    omega
  obtain ⟨i,mi,li⟩ := bad
  have im := (mem_filter.mp mi).1
  have b := single_le_sum (f:=excess) (fun _ _ => Nat.zero_le _) im
  have ip : excess i ≥ 1 := by unfold excess;omega
  have pe : P.card=12 := by omega
  have linear (j) (mj : j ∈ J) (k) (mk : k ∈ J) (ne : j ≠ k) :
      (A j ∩ A k).card ≤ 1 := by
    have c := ph.meet j mj k mk ne
    rw [show A j ∩ A k = (B j ∩ B k).erase x by ext; simp [A];tauto,
       card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp mj).2,(mem_filter.mp mk).2⟩)]
    omega
  have four (j) (mj : j ∈ J.erase i) : (A j).card=4 := by
    obtain ⟨ne,jm⟩ := mem_erase.mp mj
    obtain ⟨m0,m1⟩ := mem_filter.mp jm
    have e := single_le_sum (f:=excess) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,m0⟩)
    rw [← add_sum_erase _ _ im] at sumdef
    have up : (A j).card ≤ 4 := by
      unfold A; rw [card_erase_of_mem m1];have := small _ m0;omega
    unfold excess at *
    omega
  have b4 := nineExclusion ph0 yc (show J.erase i ⊆ I from
    (erase_subset _ _).trans (filter_subset _ _)) (by rw [card_erase_of_mem mi,m]) four
    (fun j u k v => linear j (mem_erase.mp u).2 k (mem_erase.mp v).2)
  change P.card ≤ 4 at b4
  omega
end Z
