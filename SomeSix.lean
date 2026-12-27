import HotSix
import EightAny
open Finset Z R2
namespace Best
open Sharp (Linear seven linearFour)
variable {X I L : Finset F5.V} {B : F5.V → Finset F5.V}
set_option maxHeartbeats 2600000
theorem forcedSix (h : Pack X I B) (hx : X.card=12) (hi : I.card=29)
    (ls : L ⊆ I) (lin : Linear L B) (w : 125 ≤ weight I B) (r : 135 ≤ weight I B + L.card) :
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
  have re (U : Finset F5.V) (us : U ⊆ L) : Linear U B :=
    fun i mi j mj => lin _ (us mi) _ (us mj)
  by_cases eq : P.card=12
  · have t := sum_le_sum (s:=I) (f:=fun j => (B j).card)
      (g:=fun j => 3+(if (B j).card=4 then 1 else 0)+2*(if (B j).card=5 then 1 else 0))
      (by intro j mj;have := small j mj; split_ifs <;> omega)
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hi,← card_filter] at t
    change weight I B ≤ 29*3 + Q.card + 2*P.card at t
    have f := seven h hx small eq (show 13 ≤ Q.card by omega) (js.trans ls) large (re _ js)
    omega
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show 8 ≤ J.card by omega)
  have u := us.trans js
  have big := linearFour h hx (u.trans ls) uc (fun i m => large _ (us m)) (re _ u)
  have m : P.card ≤ 8 := Sharp.eightAny h hx (by omega) (u.trans ls) uc big (re _ u)
  omega

theorem someSix (h : Pack X I B) (hx : X.card=13) (hi : I.card=29)
    (w : weight I B=135) : ∃ j ∈ I, (B j).card=6 := by
  obtain ⟨x,mx,l⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have t := Z.thirt h hx (by omega) (by omega)
  have u := sum_le_sum l
  rw [sum_const,smul_eq_mul,hx,Z.loadTotal h.sub] at u
  let J := I.filter fun i => x ∈ B i
  let A i := (B i).erase x
  have c : load I B x=J.card := rfl
  have e : weight I A + J.card = weight I B := Z.weightErase x I B
  have hj := Z.packDelete h x
  have yc : (X.erase x).card=12 := by rw [card_erase_of_mem mx,hx]
  have lin : Linear J A := by
    intro i mi j mj ne
    have p := h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne
    rw [show A i ∩ A j = (B i ∩ B j).erase x by ext; simp [A];tauto,
       card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp mi).2,(mem_filter.mp mj).2⟩)]
    omega
  obtain ⟨i,mi,bi⟩ := forcedSix (B:=A) hj yc hi (show J ⊆ I from filter_subset _ _) lin
    (by omega) (by omega)

  have size := sixUpper h hx hi w i mi
  have bound := bi.trans (card_le_card (erase_subset _ _))
  exact ⟨i,mi,by omega⟩
#print axioms someSix
end Best
