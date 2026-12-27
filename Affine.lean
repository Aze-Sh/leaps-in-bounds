import Result
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

set_option maxHeartbeats 2000000
theorem linkCount (h : Pack X I B) (hx : X.card=12) {L : Finset ι}
    (ls : L ⊆ I) (lc : L.card=9)
    (four : ∀ i ∈ L, (B i).card=4)
    (lin : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (∀ x ∈ X, load L B x = 3) ∧
    (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card = 1) := by
  have atMost (x : α) (mx : x ∈ X) : load L B x ≤ 3 := by
    let J := L.filter (x ∈ B ·)
    have dis : (↑J : Set ι).PairwiseDisjoint (fun i => (B i).erase x) := by
      intro i mi j mj ne
      have p := mem_filter.mp (show i ∈ J from mi)
      have q := mem_filter.mp (show j ∈ J from mj)
      apply disjoint_left.mpr
      intro y yi yj
      exact (mem_erase.mp yi).1 ((card_le_one.mp (lin _ p.1 _ q.1 ne)) y
        (mem_inter.mpr ⟨(mem_erase.mp yi).2,(mem_erase.mp yj).2⟩) x (mem_inter.mpr ⟨p.2,q.2⟩))
    have b := card_le_card (show J.biUnion (fun i => (B i).erase x) ⊆ X.erase x by
      exact biUnion_subset.mpr fun i mi => erase_subset_erase x (h.sub i (ls (mem_filter.mp mi).1)))
    rw [card_biUnion dis, card_erase_of_mem mx,hx] at b
    have q : ∑ i ∈ J, ((B i).erase x).card = J.card*3 := by
      apply sum_eq_card_nsmul
      intro i mi;obtain ⟨fi,gi⟩ := mem_filter.mp mi
      rw [card_erase_of_mem gi,four i fi]
    change J.card ≤ 3
    omega
  have all3 (x : α) (mx : x ∈ X) : load L B x = 3 := by
    by_contra bad
    have t := sum_lt_sum atMost ⟨x,mx,(atMost x mx).lt_of_ne bad⟩
    rw [loadTotal (fun i fi => h.sub i (ls fi)),sum_const,smul_eq_mul,hx] at t
    have g : weight L B=L.card*4 := sum_eq_card_nsmul four
    omega
  refine ⟨all3,?_⟩
  intro i mi j mj ne
  by_contra bad
  have ma := sum_lt_sum (s:=L.erase i) (f:=fun a => (B i ∩ B a).card) (g:=fun _ => 1)
    (fun a ha => lin _ mi _ (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm)
    ⟨j,mem_erase.mpr ⟨ne.symm,mj⟩,(lin _ mi _ mj ne).lt_of_ne bad⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem mi, lc] at ma
  have t : ∑ x ∈ B i, load L B x = (B i).card * 3 :=
    sum_eq_card_nsmul (fun x z => all3 x (h.sub i (ls mi) z))
  rw [sumLoads,← add_sum_erase _ _ mi,inter_self,four i mi] at t
  omega
end Z
