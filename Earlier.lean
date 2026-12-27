import Result
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem wide (h : Pack X I B) (hx : X.card ≤ 13) (hi : 25 ≤ I.card)
    {i : ι} (mem : i ∈ I) (big : 6 ≤ (B i).card) (out : X.card - (B i).card ≤ 7) :
    14 * weight I B ≤ 14*(B i).card + (I.card-1)*50 +
      3*((B i).card * (X.card-(B i).card).choose 2) + 2*(X.card-(B i).card).choose 3 := by
  have hh := restrictPack h (erase_subset i I)
  have l := lin hh (h.sub i mem) 14 50 3 2 (fun _ => 0) (by
    intro j hj
    have a := h.meet j (mem_erase.mp hj).2 i mem (mem_erase.mp hj).1
    have b := card_le_card (sdiff_subset_sdiff (h.sub j (mem_erase.mp hj).2) (Subset.refl (B i)))
    rw [card_sdiff_of_subset (h.sub i mem)] at b
    have c := card_sdiff_add_card_inter (B j) (B i)
    rw [← c]
    have f := b.trans out
    generalize (B j ∩ B i).card = v at a ⊢
    generalize (B j \ B i).card = w at f ⊢
    interval_cases v <;> interval_cases w <;> decide)
  simp only [sum_const_zero,card_erase_of_mem mem,weight] at l
  unfold weight
  rw [← add_sum_erase _ _ mem]
  omega
end Z
