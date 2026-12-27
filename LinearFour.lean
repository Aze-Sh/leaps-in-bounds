import MixedFinish
import Seven
import Fano3
open Finset
namespace Sharp
open Z (Pack weight load)
variable {X I L : Finset V} {B : V → Finset V}
set_option maxHeartbeats 2400000
theorem linearFour (h : Pack X I B) (hx : X.card=12)
    (ls : L ⊆ I) (lc : L.card=8) (large : ∀ i ∈ L, 4 ≤ (B i).card) (lin : Linear L B) :
    ∀ i ∈ L, (B i).card=4 := by
  let F (y : V) := L.filter (y ∈ B ·)
  have d : (↑X : Set V).PairwiseDisjoint (fun y => powersetCard 2 (F y)) := by
    intro y my z mz yn
    apply disjoint_left.mpr
    intro u hy hz
    obtain ⟨s,c⟩ := mem_powersetCard.mp hy
    obtain ⟨t,_⟩ := mem_powersetCard.mp hz
    obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp (show 1 < u.card by omega)
    obtain ⟨il,yi⟩ := mem_filter.mp (s mi)
    obtain ⟨jl,yj⟩ := mem_filter.mp (s mj)
    exact yn (card_le_one.mp (lin _ il _ jl ij) y (mem_inter.mpr ⟨yi,yj⟩) z
      (mem_inter.mpr ⟨(mem_filter.mp (t mi)).2,(mem_filter.mp (t mj)).2⟩))
  have u := card_le_card (show X.biUnion (fun y => powersetCard 2 (F y)) ⊆ L.powersetCard 2 by
    apply biUnion_subset.mpr
    intro y _ a ha
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans (filter_subset _ _),(mem_powersetCard.mp ha).2⟩)
  rw [card_biUnion d,card_powersetCard,lc] at u
  simp only [card_powersetCard] at u
  have v := sum_le_sum (s:=X) (f:=fun y => 2*(F y).card) (g:=fun y => (F y).card.choose 2+3)
    (by intro y _; have a := (card_le_card (show F y ⊆ L from filter_subset _ _)).trans lc.le
        generalize (F y).card = k at a ⊢
        interval_cases k <;> decide)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hx] at v
  have hh : ∑ y ∈ X, (F y).card = weight L B := Z.loadTotal (Z.restrictPack h ls).sub
  rw [hh] at v
  norm_num [Nat.choose] at u
  intro i mi
  by_contra ne
  have t := sum_lt_sum large ⟨i,mi,lt_of_le_of_ne (large _ mi) (Ne.symm ne)⟩
  rw [sum_const,smul_eq_mul,lc] at t
  change 8*4 < weight L B at t
  omega

theorem forcedSix (h : Pack X I B) (hx : X.card=12) (hi : I.card=28)
    (ls : L ⊆ I) (lin : Linear L B) (w : 121 ≤ weight I B) (r : 131 ≤ weight I B + L.card) :
    ∃ i ∈ I, 6 ≤ (B i).card := by
  by_contra! bad
  have small (i) (m : i ∈ I) : (B i).card≤5 := Nat.le_of_lt_succ (bad i m)
  let P := I.filter (fun i => (B i).card=5)
  let Q := I.filter (fun i => (B i).card=4)
  have pc : P.card ≤ 12 := (Z.fiveBound (Z.restrictPack h (show P ⊆ I from filter_subset _ _))
    hx.le (fun i mi => (mem_filter.mp mi).2)).trans hx.le
  let excess i := 4 - (B i).card
  have sumdef : weight I B + (∑ i ∈ I, excess i) = I.card*4+P.card := by
    unfold weight P
    rw [← sum_add_distrib,card_filter,← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    have := small i mi
    unfold excess
    split <;> omega
  let J := L.filter (fun i => 4 ≤ (B i).card)
  have js : J ⊆ L := filter_subset _ _
  have jc : L.card ≤ J.card + ∑ i ∈ I, excess i := by
    have t := sum_le_sum (s:=L) (f:=fun _ => 1)
      (g:=fun i => (if 4 ≤ (B i).card then 1 else 0)+excess i)
      (by intro i _; unfold excess;split <;> omega)
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter] at t
    exact t.trans (Nat.add_le_add_left (sum_le_sum_of_subset ls) _)
  have large (i) (m : i ∈ J) : 4 ≤ (B i).card := (mem_filter.mp m).2
  have re (U : Finset V) (us : U ⊆ L) : Linear U B :=
    fun i mi j mj => lin _ (us mi) _ (us mj)
  by_cases eq : P.card=12
  · have t := sum_le_sum (s:=I) (f:=fun j => (B j).card)
      (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0))
      (by intro j mj;have := small j mj; split_ifs <;> omega)
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at t
    change weight I B ≤ 28*3 + Q.card + 2*P.card at t
    have f := seven h hx small eq (show 13 ≤ Q.card by omega) (js.trans ls) large (re _ js)
    omega
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show 8 ≤ J.card by omega)
  have u := us.trans js
  have big := linearFour h hx (u.trans ls) uc (fun i m => large _ (us m)) (re _ u)
  have m : P.card ≤ 8 := eight h hx hi (u.trans ls) uc big (re _ u)
  omega
end Sharp
