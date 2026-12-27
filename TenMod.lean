import Fano3
open Finset
namespace Sharp
open Z (Pack weight)
variable {X I S T : Finset V} {B : V → Finset V}
set_option maxHeartbeats 2000000

theorem atMostEight (h : Pack X I B) (sc : S.card=5) (tc : T.card=5) (d : Disjoint S T)
    {x} (mx : x ∈ S) (hit : ∀ i ∈ I, x ∈ B i)
    (shape : ∀ i ∈ I, (B i ∩ S).card=2 ∧ (B i ∩ T).card=2) : I.card≤8 := by
  let U := S.erase x
  have uc : U.card=4 := by unfold U;rw [card_erase_of_mem mx,sc]
  have c (i) (m : i ∈ I) : (U ∩ B i).card = 1 := by
    rw [show U ∩ B i = (B i ∩ S).erase x by ext; simp [U];tauto,
      card_erase_of_mem (mem_inter.mpr ⟨hit i m,mx⟩),(shape i m).1]
  have p (y) (my : y ∈ U) : Z.load I B y ≤ 2 := by
    let K := I.filter (y ∈ B ·)
    have dis : (↑K : Set V).PairwiseDisjoint (fun i => B i ∩ T) := by
      intro i mi j mj ne
      obtain ⟨im,yi⟩ := mem_filter.mp (show i ∈ K from mi)
      obtain ⟨jm,yj⟩ := mem_filter.mp (show j ∈ K from mj)
      obtain ⟨yn,ys⟩ := mem_erase.mp my
      apply disjoint_left.mpr
      intro z zi zj
      have zm := (mem_inter.mp zi).2
      have zx : z ≠ x := fun e => disjoint_left.mp d (e.symm ▸ mx) zm
      have zy : z ≠ y := fun e => disjoint_left.mp d (e.symm ▸ ys) zm
      have sub : ({z,y,x} : Finset V) ⊆ B i ∩ B j := by
        simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
        exact ⟨⟨(mem_inter.mp zi).1,(mem_inter.mp zj).1⟩,⟨yi,yj⟩,hit i im,hit j jm⟩
      have v := (card_le_card sub).trans (h.meet _ im _ jm ne)
      simp [zx,zy,yn] at v
    have b := card_le_card (show K.biUnion (fun i => B i ∩ T) ⊆ T from
       biUnion_subset.mpr (fun _ _ => inter_subset_right))
    have eq : (∑ i ∈ K, (B i ∩ T).card)=K.card*2 :=
      sum_eq_card_nsmul (fun i mi => (shape i (mem_filter.mp mi).1).2)
    rw [card_biUnion dis,tc,eq] at b
    change K.card ≤ 2
    omega
  have z := sum_le_sum p
  rw [Z.sumLoads,sum_const,smul_eq_mul,uc,sum_congr rfl c,sum_const,smul_eq_mul] at z
  omega

theorem localMod (h : Pack X I B) (sc : S.card=5) (tc : T.card=5) (d : Disjoint S T)
    {x} (mx : x ∈ S) (hit : ∀ i ∈ I, x ∈ B i)
    (lim : ∀ i ∈ I, (B i ∩ S).card ≤ 2) (out : ∀ i ∈ I, (B i ∩ T).card ≤ 4) :
    (∑ i ∈ I, (B i ∩ T).card.choose 2) +
    (∑ i ∈ I, if (B i ∩ S).card=2 ∧ (B i ∩ T).card=2 then 1 else 0) ≤
    17 + ∑ i ∈ I, if (B i ∩ S).card=1 ∧ (B i ∩ T).card=2 then 1 else 0 := by
  have a := Z.pairPack h hit T (disjoint_left.mp d mx)
  rw [tc] at a
  norm_num [Nat.choose] at a
  let P := fun i => (B i ∩ S).card=2 ∧ (B i ∩ T).card=2
  have u : (I.filter P).card ≤ 8 := atMostEight
    (Z.restrictPack h (filter_subset _ _)) sc tc d mx
    (fun _ m => hit _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
  let v (i) := (B i ∩ T).card.choose 2 / 3
  have t := sum_congr (s₁:=I) rfl (f:=fun i => (B i ∩ T).card.choose 2)
    (g:=fun i => 3*v i + (if (B i ∩ S).card=2 ∧ (B i ∩ T).card=2 then 1 else 0) +
      (if (B i ∩ S).card=1 ∧ (B i ∩ T).card=2 then 1 else 0)) (by
      intro i mi
      have pos : 0 < (B i ∩ S).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨hit i mi,mx⟩⟩
      have l := lim i mi
      have b := out i mi
      unfold v
      generalize (B i ∩ S).card=p at pos l ⊢
      generalize (B i ∩ T).card=q at b ⊢
      interval_cases p <;> interval_cases q <;> decide)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at t
  unfold P at u
  rw [card_filter] at u
  omega
end Sharp
