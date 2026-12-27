import CrossCap
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

set_option maxHeartbeats 2400000
theorem sharp12 (h : Pack X I B) (hx : X.card=12) (hi : I.card=26) :
    weight I B ≤ 116 := by
  obtain ⟨r,hr,ma⟩ := exists_max_image I (fun i => (B i).card) (card_pos.mp (by omega))
  by_cases a : (B r).card ≤ 5
  · have u := (small5 h hx.le (fun i mi => (ma i mi).trans a)).1
    omega
  have cr := (card_le_card (h.sub r hr)).trans hx.le
  by_cases l : 7 ≤ (B r).card
  · have t := heavy h hx.le hi.ge hr (by omega) (by omega)
    rw [hx,hi] at t
    generalize (B r).card = k at l cr t
    interval_cases k <;> norm_num [Nat.choose] at t <;> omega
  have sr : (B r).card=6 := by omega
  by_cases mx : ∃ j ∈ I.erase r, 5 ≤ (B j \ B r).card
  · obtain ⟨j,hj,uj⟩ := mx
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
  by_contra! bad
  let J := I.erase r
  let T := X \ B r
  let A i := (B i ∩ B r).card
  let D i := (B i \ B r).card
  have jc : J.card = 25 := by unfold J;rw [card_erase_of_mem hr,hi]
  have tc : T.card = 6 := by unfold T;rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dd (i) (mi : i ∈ J) : B i \ B r = B i ∩ T := by
    ext x; simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i (mem_erase.mp mi).2 e.1,e.2⟩, fun e => ⟨e.1,e.2.2⟩⟩
  have q := restrictPack h (show J ⊆ I from erase_subset _ _)
  have w : weight I B = 6+weight J B := by
    unfold J weight; rw [← add_sum_erase _ _ hr,sr]
  have typ (i) (mi : i ∈ J) : A i ≤ 2 ∧ D i ≤ 4 :=
    ⟨h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1, Nat.le_of_lt_succ (mx i mi)⟩
  let sl i := 32 + 2*(A i*(D i).choose 2) + (D i).choose 3 - 9*(B i).card
  have l := lin q (h.sub r hr) 9 32 2 1 sl (by
    intro i mi
    obtain ⟨v,u⟩ := typ i mi
    change 9*(B i).card+sl i ≤ 32+2*(A i*(D i).choose 2)+1*(D i).choose 3
    unfold sl
    have e : (B i).card = D i + A i := (card_sdiff_add_card_inter _ _).symm
    rw [e]
    generalize A i = y at v ⊢
    generalize D i = z at u ⊢
    interval_cases y <;> interval_cases z <;> decide)
  rw [jc,sr,hx] at l
  norm_num [Nat.choose] at l
  have ww : weight J B = 111 := by omega
  have spec (i) (mi : i ∈ J) :
      (A i=0 ∧ D i=4) ∨ (A i=2 ∧ D i=2) ∨ (A i=2 ∧ D i=3) := by
    obtain ⟨v,u⟩ := typ i mi
    have le : sl i ≤ 1 := (single_le_sum (f:=sl) (fun _ _ => Nat.zero_le _) mi).trans (by omega)
    unfold sl at le
    have e : (B i).card = D i + A i := (card_sdiff_add_card_inter _ _).symm
    rw [e] at le
    generalize A i = y at v le ⊢
    generalize D i = z at u le ⊢
    revert le
    interval_cases y <;> interval_cases z <;> decide
  have s1 : weight J B = 4*J.card+(J.filter fun i => D i=3).card := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,← sum_const,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    have := spec i mi
    have e : (B i).card = D i + A i := (card_sdiff_add_card_inter _ _).symm
    split <;> omega
  have j3 : (J.filter fun i => D i=3).card = 11 := by omega
  have au := tripleBudget q (B r) 1 2 rfl
  simp only [Nat.choose_one_right,sr,show (X \ B r).card = 6 from tc] at au
  change ∑ i ∈ J, A i * (D i).choose 2 ≤ 90 at au
  have s2 := sum_le_sum (s:=J)
    (f:=fun i => 2+4*(if D i=3 then 1 else 0))
    (g:=fun i => A i*(D i).choose 2 + 2*(if D i=4 then 1 else 0))
    (by
     intro i mi
     rcases spec i mi with ⟨v,z⟩|⟨v,z⟩|⟨v,z⟩ <;> rw [v,z] <;> decide)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at s2
  have j4 : 1 < (J.filter fun i => D i=4).card := by omega
  obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp j4
  obtain ⟨fi,ci⟩ := mem_filter.mp mi
  obtain ⟨fj,cj⟩ := mem_filter.mp mj
  apply no11mixed q sr tc disjoint_sdiff_self_right (filter_subset _ _) j3 _ fi fj ij
  · rw [← dd i fi];exact ci
  · rw [← dd j fj];exact cj
  · intro y my
    obtain ⟨ly,cy⟩ := mem_filter.mp my
    rw [← dd y ly]
    change A y=2 ∧ D y=3
    have := spec y ly
    omega
#print axioms sharp12
end Z
