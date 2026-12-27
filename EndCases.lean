import Transfer
import Outreach
open Finset Z R2
namespace Sharp
open F5 (extracted binsOf presentMono)
set_option maxHeartbeats 1800000

theorem critical11 (avoid : Quick.Avoid 11 3 F5.h0)
    (A : M) (f : Free A) (mass : total A=330)
    (i : V) (size : d A i=11) (w : cost A i=117) : 4 ≤ recv A i := by
  have guard (x) (m : x ∈ row A i) (h : d (tr A) x=6) : 4 ≤ recv A i := by
    have q : coin (tr A) x i=4 := by simp [coin,h]
    have a := single_le_sum (f:=fun x => coin (tr A) x i) (fun _ _ => Nat.zero_le _) m
    rw [q] at a
    exact a
  by_contra! bad
  change (row A i).card=11 at size
  let I := univ.erase i
  let B j := row A i ∩ row A j
  have h : Pack (row A i) I B := packRow A f i
  have n : I.card=28 := by simp [I]
  have z : weight I B=117 := w
  obtain ⟨p,q,l⟩ := topEleven node0_0 h size n z
  obtain ⟨sys',inF,cp,cq⟩ := extracted h size
  have covered (x) (mx : x ∈ row A i) : ∃ u ∈ binsOf I B 4, x ∈ u := by
    have mk := ten (packDelete h x) (by rw [card_erase_of_mem mx,size]) (by omega)
      (fun j mj => (card_le_card (erase_subset _ _)).trans (l _ mj).2)
    have b := weightErase x I B
    have t : (I.filter fun j => x ∈ B j) = (row (tr A) x).erase i := by
      ext y
      simp only [I,B,mem_filter,mem_erase,mem_univ,true_and,mem_inter,mx]
      simp [row,tr]
    have e : load I B x+1=d (tr A) x := by
      rw [load,t]
      exact card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
    have r : d (tr A) x ≠ 6 := fun e => (Nat.not_le_of_gt bad) (guard x mx e)
    have g : 6 ≤ load I B x := by omega
    obtain ⟨j,mj,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show (I.filter (fun j => (B j).card=5)).card < (I.filter fun j => x ∈ B j).card by
        exact lt_of_eq_of_lt p (Nat.lt_of_succ_le g))
    obtain ⟨v,m⟩ := mem_filter.mp mj
    have sz : (B j).card=4 := by
      have := l j v
      by_contra n4
      exact ne (mem_filter.mpr ⟨v,by omega⟩)
    exact ⟨B j,mem_image_of_mem _ (mem_filter.mpr ⟨v,sz⟩),m⟩
  have v := F5.done11 _ _ _ sys' (cp.trans p) (cq.trans q) covered
  have u := avoid A f i size (presentMono v inF)
  have t := splitMass A i (row A i)
  rw [occCost,w,size,mass,show d A i=11 from size] at t
  omega

theorem avoid124 (A : M) (f : Free A) (mass : total A=330)
    (i : V) (k : d A i=12) (w : cost A i=124) : False := by
  let S := row A i
  have size : S.card=12 := k
  have sub : S ⊆ row A i := Subset.refl _
  let J := univ.erase i
  let R j := S ∩ row A j
  have h : Pack S J R := rowBound _ f _ _ sub
  have c : J.card=28 := by simp [J]
  have u : weight J R = 124 := w
  have sm := noSix123 h size c (by omega)
  have b := (tw h size (by omega) (by omega)).2.1 (by omega) (by omega)
  obtain ⟨sy,inc,ep,eq⟩ := extracted h size
  have a := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card)
    (g:=fun j => 4+if (R j).card=5 then 1 else 0) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  have e := sum_congr (s₁:=J) rfl (f:=fun j => (R j).card+(if (R j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := sm _ mj;have := b _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at a e
  change (∑ j ∈ J, (R j).card) = 124 at u
  rw [u,c] at a e
  have p12 : (J.filter fun i => (R i).card=5).card=12 := by
    exact (show _ = 12 from (Nat.add_left_cancel (show 28*4 + _ = 28*4+12 from a.symm)))
  have q16 : (J.filter fun i => (R i).card=4).card=16 := by
    exact Nat.add_left_cancel (show 124 + _ = 124 + 16 from e)
  have q := F5.done12 _ _ _ sy (ep.trans p12) (eq.trans q16)
  have t := splitMass A i (row A i)
  rw [mass,k,occCost,w,show (row A i).card=12 from k] at t
  have e : 24 ≤ extra A i S := by unfold S;omega
  apply (Nat.not_lt_of_ge e)
  apply F5.outside12 F5.allTables f size
  rcases q with t|t|t|t|t
  · exact Or.inl (presentMono t inc)
  · exact Or.inr (Or.inl (presentMono t inc))
  · exact Or.inr (Or.inr (Or.inl (presentMono t inc)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (presentMono t inc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (presentMono t inc))))

#print axioms critical11
#print axioms avoid124
end Sharp
