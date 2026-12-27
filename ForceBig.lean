import Reindex30
open Finset Z
namespace Mark
open Sharp (Linear eight linearFour)
variable {X I L : Finset V} {B : V → Finset V}
set_option maxHeartbeats 2200000
theorem forcedSix (h : Pack X I B) (hx : X.card=12) (hi : I.card=29)
    (ls : L ⊆ I) (lin : Linear L B) (w : 126 ≤ weight I B) (r : 136 ≤ weight I B + L.card) :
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
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show 8 ≤ J.card by omega)
  have u := us.trans js
  have big := linearFour h hx (u.trans ls) uc (fun i m => large _ (us m)) (re _ u)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨jm,z⟩ := mem_filter.mp mj
  have nu : U ⊆ I.erase j := by
    intro i mi
    exact mem_erase.mpr ⟨fun e => by subst i; have := big j mi;omega,ls (u mi)⟩
  have f := eight (restrictPack h (erase_subset j I)) hx (by rw [card_erase_of_mem jm,hi]) nu uc big (re _ u)
  rw [filter_erase] at f
  change (P.erase j).card ≤ 8 at f
  rw [card_erase_of_mem mj] at f
  omega
#print axioms forcedSix
end Mark
