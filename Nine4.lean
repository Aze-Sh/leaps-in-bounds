import Independent
open Finset Z
namespace R4
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}
theorem capNine (p : Pack X I B) (x : X.card=9) (c : I.card=26) :
    weight I B ≤ 96 := by
  have l := countTriples p
  rw [x] at l
  norm_num [Nat.choose] at l
  by_contra! too
  have small (i) (mi : i ∈ I) : (B i).card ≤ 4 := by
    by_contra! bad
    have s := sum_le_sum (s:=I) (f:=fun j => 3*(B j).card + (if i=j then 2 else 0))
      (g:=fun j => (B j).card.choose 3 + 8) (by
        intro j mj
        have m := (card_le_card (p.sub j mj)).trans x.le
        split
        next he =>
          subst j
          generalize (B i).card=k at bad m ⊢
          interval_cases k <;> decide
        next =>
          generalize (B j).card=k at m ⊢
          interval_cases k <;> decide)
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,c,smul_eq_mul] at s
    simp only [sum_ite_eq,mi,if_true] at s
    unfold weight at *
    omega
  let J := I.filter (fun j => (B j).card=4)
  let F (j : ι) := powersetCard 2 (B j)
  have pair (P) (mp : P ∈ powersetCard 2 X) : load J F P ≤ 3 := by
    obtain ⟨sub,e⟩ := mem_powersetCard.mp mp
    let L := J.filter (P ∈ F ·)
    have q := tripleBudget (restrictPack p (show L ⊆ I from (filter_subset _ _).trans (filter_subset _ _))) P 2 1 rfl
    have eq (i) (mi : i ∈ L) : (B i ∩ P).card.choose 2 * (B i \ P).card.choose 1 = 2 := by
      have h := (mem_powersetCard.mp (mem_filter.mp mi).2).1
      have u : (B i).card=4 := (mem_filter.mp (mem_filter.mp mi).1).2
      rw [inter_eq_right.mpr h,card_sdiff_of_subset h,u,e]
      decide
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,card_sdiff_of_subset sub,e,x] at q
    change L.card * 2 ≤ 7 at q
    change L.card ≤ 3
    omega
  have t := sum_le_sum pair
  have sub (j) (mj : j ∈ J) : F j ⊆ powersetCard 2 X := by
    intro P mp
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp mp).1.trans (p.sub j (mem_filter.mp mj).1),
      (mem_powersetCard.mp mp).2⟩
  rw [loadTotal sub,sum_const,smul_eq_mul,card_powersetCard,x] at t
  have eq (j) (mj : j ∈ J) : (F j).card=6 := by
    unfold F
    rw [card_powersetCard,(mem_filter.mp mj).2];decide
  unfold weight at t
  rw [sum_congr rfl eq,sum_const,smul_eq_mul] at t
  change J.card*6 ≤ 108 at t
  have q := sum_le_sum (s:=I) (f:=fun j => (B j).card)
    (g:=fun j => 3 + if (B j).card=4 then 1 else 0)
    (by intro j mj; have := small j mj; split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,c,← card_filter] at q
  change weight I B ≤ 26*3+J.card at q
  omega
#print axioms capNine
end R4
