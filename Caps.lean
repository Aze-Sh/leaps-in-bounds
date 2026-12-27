import Twelve
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tw (h : Pack X I B) (hx : X.card=12) (hi : 27 ≤ I.card) (hu : I.card ≤ 29) :
    weight I B ≤ I.card*4+12 ∧
    (weight I B = I.card*4+12 → 28 ≤ I.card → ∀ i ∈ I, 4 ≤ (B i).card) ∧
    (weight I B = I.card*4+12 → 29 ≤ I.card → ∀ i ∈ I, (B i).card ≤ 5) := by
  obtain ⟨r,hr,ma⟩ := exists_max_image I (fun i => (B i).card) (card_pos.mp (by omega))

  by_cases a : (B r).card ≤ 5
  · have u := small5 h (by omega) (fun i mi => (ma i mi).trans a)
    rw [hx] at u
    exact ⟨u.1,fun e _ => u.2 e.ge,fun _ _ i mi => (ma i mi).trans a⟩
  suffices weight I B < I.card*4+12 ∨
      (weight I B = I.card*4+12 ∧ I.card < 29 ∧ (28 ≤ I.card → ∀ i ∈ I, 4 ≤ (B i).card)) by
    rcases this with ht|⟨e,l,s⟩
    · exact ⟨ht.le,fun e => by omega,fun e => by omega⟩
    · exact ⟨e.le,fun _ => s,fun _ w => by omega⟩
  have cr := (card_le_card (h.sub r hr)).trans hx.le
  by_cases l : 7 ≤ (B r).card
  · left
    have t := heavy h hx.le (by omega) hr (by omega) (by omega)
    rw [hx] at t
    generalize (B r).card = k at l cr t
    interval_cases k <;> norm_num [Nat.choose] at t <;> omega
  have sr : (B r).card=6 := by omega
  by_cases mx : ∃ j ∈ I.erase r, 5 ≤ (B j \ B r).card
  · left
    obtain ⟨j,hj,uj⟩ := mx
    have jm := (mem_erase.mp hj).2
    have sub : (I.erase r).erase j ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
    have t := special (restrictPack h sub) (h.sub r hr)
      (sdiff_subset_sdiff (h.sub j jm) (Subset.refl _)) sr uj hx (by
        intro i mi
        exact ⟨h.meet i (sub mi) r hr (mem_erase.mp (mem_erase.mp mi).2).1,
          (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
            (h.meet i (sub mi) j jm (mem_erase.mp mi).1)⟩)
    rw [card_erase_of_mem hj,card_erase_of_mem hr] at t
    unfold weight at *
    rw [← add_sum_erase _ _ hr,← add_sum_erase _ _ hj]
    have := ma j jm
    omega
  push Not at mx
  let E i := if (B i).card ≤ 3 then 5 else 0
  have t := lin (restrictPack h (erase_subset r I)) (h.sub r hr) 9 32 2 1 E (by
    intro i mi
    have d := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
    have f : (B i \ B r).card ≤ 4 := by have := mx i mi; omega
    unfold E
    rw [← card_sdiff_add_card_inter (B i) (B r)]
    generalize (B i ∩ B r).card = v at d ⊢
    generalize (B i \ B r).card = w at f ⊢
    interval_cases v <;> interval_cases w <;> decide)
  rw [card_erase_of_mem hr,hx,sr] at t
  norm_num [Nat.choose] at t
  have w : weight I B = 6+weight (I.erase r) B := by
    unfold weight; rw [← add_sum_erase _ _ hr,sr]
  by_cases low : weight I B < I.card*4+12
  · exact Or.inl low
  refine Or.inr ⟨by omega,by omega,?_⟩
  intro e j mj
  by_cases m : j=r
  · subst j; omega
  have b := single_le_sum (f:=E) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨m,mj⟩)
  by_contra! bad
  rw [show E j = 5 by simp [E,show (B j).card ≤ 3 by omega]] at b
  omega

theorem thirt (h : Pack X I B) (hx : X.card=13) (hi : 27 ≤ I.card) (hu : I.card ≤ 29) :
    weight I B ≤ I.card*4+21 := by
  by_contra! bad
  obtain ⟨x,mx,l⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have del := packDelete h x
  have t := tw del (by rw [card_erase_of_mem mx,hx]) hi hu
  have q := sum_le_sum l
  rw [sum_const,smul_eq_mul,loadTotal h.sub,hx] at q
  have w := weightErase x I B
  have m : load I B x = 10 := by omega
  have eq : weight I (fun i => (B i).erase x) = I.card*4+12 := by omega
  have big : ∀ i ∈ I, 4 ≤ ((B i).erase x).card := by
    by_cases he : 28 ≤ I.card
    · exact t.2.1 eq he
    have small (i) (mi : i ∈ I) : (B i).card ≤ 5 := by
      have low := sum_le_sum (s:=B i) (fun y hy => l y (h.sub i mi hy))
      rw [sum_const,smul_eq_mul,m,sumLoads,← add_sum_erase _ _ mi,inter_self] at low
      have cap := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
        (fun j hj => h.meet i mi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      rw [smul_eq_mul,card_erase_of_mem mi] at cap
      omega
    exact (small5 del (by rw [card_erase_of_mem mx,hx]) (fun i mi =>
      (card_le_card (erase_subset _ _)).trans (small i mi))).2 (by rw [eq,card_erase_of_mem mx,hx])
  let J := I.filter (x ∈ B ·)
  change J.card = 10 at m
  let A (i : ι) := (B i).erase x
  have target : 40 ≤ weight J A := by
    have e := sum_le_sum (s:=J) (fun i mi => big i (mem_filter.mp mi).1)
    rw [sum_const,smul_eq_mul,m] at e
    exact e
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
  omega
end Z
