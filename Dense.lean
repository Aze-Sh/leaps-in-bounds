import CrossCap
import Nine
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

set_option maxHeartbeats 3000000
theorem denseSmall (h : Pack X I B) (hx : X.card=13)
    (sz : I.card=28 ∨ I.card=29) (w : weight I B=I.card*4+21)
    (l : ∀ x ∈ X, 10 ≤ load I B x) (r) (hr : r ∈ I) : (B r).card ≤ 5 := by
  have maxd (i) (mi : i ∈ I) : (B i).card ≤ 6 := by
    have low := sum_le_sum (s:=B i) (fun y hy => l y (h.sub i mi hy))
    rw [sum_const,smul_eq_mul,sumLoads,← add_sum_erase _ _ mi,inter_self] at low
    have cap := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
      (fun j hj => h.meet i mi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mi] at cap
    omega
  by_contra! gt
  let S := B r
  have sr : S.card=6 := by have := maxd r hr; unfold S; omega
  have need := sum_le_sum (s:=S) (fun x mx => l x (h.sub r hr mx))
  rw [sum_const,smul_eq_mul,sr,sumLoads,← add_sum_erase _ _ hr] at need
  have part : S ∩ B r = S := inter_self _
  rw [part,sr] at need
  by_cases dis : ∃ j ∈ I.erase r, Disjoint S (B j) ∧ 5 ≤ (B j).card
  · obtain ⟨j,mj,d,tc⟩ := dis
    let T := B j
    let U := X \ (S ∪ T)
    have su : Disjoint S U := disjoint_sdiff_self_right.mono_left subset_union_left
    have tu : Disjoint T U := disjoint_sdiff_self_right.mono_left subset_union_right
    have sub : S ∪ T ⊆ X := union_subset (h.sub r hr) (h.sub j (mem_erase.mp mj).2)
    have uc : U.card = 7 - T.card := by unfold U; rw [card_sdiff_of_subset sub,card_union_of_disjoint d,hx,sr];unfold T;omega
    let J := (I.erase r).erase j
    have jsub : J ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
    have mix := tripleMix (restrictPack h jsub) S T U d su tu
    have tm : T.card ≤ 6 := maxd j (mem_erase.mp mj).2
    change 5 ≤ T.card at tc
    have ub : S.card*(T.card*U.card) ≤ 60 := by
      rw [sr,uc]
      generalize T.card = k at tm tc ⊢
      interval_cases k <;> decide
    have a := mix.trans ub
    have t := sum_le_sum (s:=J) (f:=fun i => 4*(B i).card)
      (g:=fun i => 16+(B i ∩ S).card*((B i ∩ T).card*(B i ∩ U).card)) (by
        intro i mi
        have x : (B i ∩ S).card ≤ 2 := h.meet i (jsub mi) r hr (mem_erase.mp (mem_erase.mp mi).2).1
        have y : (B i ∩ T).card ≤ 2 := h.meet i (jsub mi) j (mem_erase.mp mj).2 (mem_erase.mp mi).1
        have z := (card_le_card (show B i ∩ U ⊆ U from inter_subset_right)).trans (show U.card ≤ 2 by omega)
        have e : (B i).card = (B i ∩ S).card+(B i ∩ T).card+(B i ∩ U).card := by
          rw [← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
              ← card_union_of_disjoint ((disjoint_sdiff_self_right : Disjoint (S ∪ T) U).mono inter_subset_right inter_subset_right),
              ← inter_union_distrib_left, show S ∪ T ∪ U=X from union_sdiff_of_subset sub,inter_eq_left.mpr (h.sub i (jsub mi))]
        rw [e]
        generalize (B i ∩ S).card = p at x ⊢
        generalize (B i ∩ T).card = q at y ⊢
        generalize (B i ∩ U).card = v at z ⊢
        interval_cases p <;> interval_cases q <;> interval_cases v <;> decide)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
    have jc : J.card = I.card-1-1 := by unfold J;rw [card_erase_of_mem mj,card_erase_of_mem hr]
    have ew : weight I B = S.card+ (T.card + ∑ i ∈ J, (B i).card) := by
      unfold weight;rw [← add_sum_erase _ _ hr,← add_sum_erase _ _ mj]
    omega
  push Not at dis
  let J := I.erase r
  have v := tripleBudget (restrictPack h (erase_subset r I)) S 1 2 rfl
  rw [card_sdiff_of_subset (show S ⊆ X from h.sub r hr),hx,sr] at v
  simp only [Nat.choose_one_right] at v
  have z := sum_le_sum (s:=J)
    (f:=fun i => 4*(B i).card+(S ∩ B i).card)
    (g:=fun i => 16+(B i ∩ S).card*(B i \ S).card.choose 2) (by
      intro i mi
      have a : (B i ∩ S).card ≤ 2 := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
      have b := maxd i (mem_erase.mp mi).2
      have lim : (B i ∩ S).card=0 → (B i).card < 5 :=
        fun h0 => dis i mi (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm];exact card_eq_zero.mp h0))
      rw [inter_comm S,← card_sdiff_add_card_inter (B i) S]
      rw [← card_sdiff_add_card_inter (B i) S] at b lim
      have c : (B i \ S).card ≤ 6 := by omega
      generalize (B i ∩ S).card=p at a b lim ⊢
      generalize (B i \ S).card=q at b lim c ⊢
      revert b lim
      interval_cases p <;> interval_cases q <;> decide)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at z
  unfold J at z
  rw [card_erase_of_mem hr] at z
  unfold weight at w
  rw [← add_sum_erase _ _ hr] at w
  change (B r).card = 6 at sr
  norm_num [Nat.choose] at v
  omega
end Z
