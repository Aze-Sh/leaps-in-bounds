import Band30
open Finset Z R2
namespace G30
set_option maxHeartbeats 2500000
variable {X : Finset F5.V} {I : Finset Pt} {B : Pt → Finset F5.V}

theorem smallOn11 (h : Pack X I B) (k : X.card=11) (c : I.card=29)
    (w : weight I B=120) (l : ∀ x ∈ X, 10 ≤ load I B x) (r) (mr : r ∈ I) :
    (B r).card ≤ 5 := by
  have big (i) (mi : i ∈ I) : (B i).card ≤ 6 := by
    have a := sum_le_sum (s:=B i) (fun x mx => l x (h.sub _ mi mx))
    rw [sum_const,smul_eq_mul,sumLoads,← add_sum_erase _ _ mi,inter_self] at a
    have b := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
      (fun j mj => h.meet _ mi _ (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mi,c] at b
    omega
  by_contra! bad
  have sr : (B r).card=6 := by have := big _ mr;omega
  let J := I.erase r
  have jc : J.card=28 := by unfold J;rw [card_erase_of_mem mr,c]
  have sub : J ⊆ I := erase_subset _ _
  have t : weight J B=114 := by
    unfold weight at w ⊢
    rw [← add_sum_erase _ _ mr,sr] at w
    unfold J;omega
  have a (i) (mi : i ∈ J) : (B i ∩ B r).card ≤ 2 :=
    h.meet _ (sub mi) _ mr (mem_erase.mp mi).1
  by_cases bx : ∃ j ∈ J, 5 ≤ (B j \ B r).card
  · obtain ⟨j,mj,b5⟩ := bx
    have cover : B j \ B r = X \ B r :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff (h.sub _ (sub mj)) (Subset.refl _))
        (by rw [card_sdiff_of_subset (h.sub _ mr),k,sr];exact b5)
    have t1 : (B j \ B r).card=5 := by rw [cover,card_sdiff_of_subset (h.sub _ mr),k,sr]
    let L := J.erase j
    have lc : L.card=27 := by unfold L;rw [card_erase_of_mem mj,jc]
    have out (i) (mi : i ∈ L) : B i \ B r ⊆ B i ∩ B j := by
      intro x mx
      have s : x ∈ B j \ B r := by
        rw [cover];exact mem_sdiff.mpr ⟨h.sub _ (sub (mem_erase.mp mi).2) (mem_sdiff.mp mx).1,(mem_sdiff.mp mx).2⟩
      exact mem_inter.mpr ⟨(mem_sdiff.mp mx).1,(mem_sdiff.mp s).1⟩
    have meet (i) (mi : i ∈ L) : (B i ∩ B j).card ≤ 2 :=
      h.meet _ (sub (mem_erase.mp mi).2) _ (sub mj) (mem_erase.mp mi).1
    have s (i) (mi : i ∈ L) : (B i).card ≤ 4 := by
      have b := (card_le_card (out i mi)).trans (meet i mi)
      have := a i (mem_erase.mp mi).2
      have := card_sdiff_add_card_inter (B i) (B r)
      omega
    have total := sum_le_card_nsmul L (fun i => (B i).card) 4 s
    rw [lc,smul_eq_mul] at total
    have tj : (B j).card + ∑ i ∈ L, (B i).card = 114 := (add_sum_erase _ _ mj).trans t
    have gj := big j (sub mj)
    have ss : (B j ∩ B r).card = 1 := by
      have := card_sdiff_add_card_inter (B j) (B r); omega
    obtain ⟨x,mx⟩ := card_pos.mp (show 0<(B j ∩ B r).card by omega)
    have low := l x (h.sub _ mr (mem_inter.mp mx).2)
    have only : I.filter (x ∈ B ·) ⊆ {r,j} := by
      intro i mi
      obtain ⟨im,xm⟩ := mem_filter.mp mi
      by_contra no
      simp only [mem_insert,mem_singleton,not_or] at no
      have mm : i ∈ L := mem_erase.mpr ⟨no.2,mem_erase.mpr ⟨no.1,im⟩⟩
      have u := sum_le_card_nsmul (L.erase i) (fun v => (B v).card) 4
        (fun v mv => s v (mem_erase.mp mv).2)
      rw [smul_eq_mul,card_erase_of_mem mm,lc] at u
      rw [← add_sum_erase _ _ mm] at tj
      have b := (card_le_card (out _ mm)).trans (meet _ mm)
      have e := card_sdiff_add_card_inter (B i) (B r)
      have g := a i (mem_erase.mp mm).2
      have z : B i \ B r = B i ∩ B j :=
        eq_of_subset_of_card_le (out _ mm) (by have := meet _ mm;omega)
      have hx : x ∈ B i \ B r := z.symm ▸ mem_inter.mpr ⟨xm,(mem_inter.mp mx).1⟩
      exact (mem_sdiff.mp hx).2 (mem_inter.mp mx).2
    have t2 := (card_le_card only).trans (show (Finset.card {r,j}) ≤ 2 by by_cases eq : r=j <;> simp [eq])
    unfold load at low;omega
  push Not at bx
  have q := tripleBudget (restrictPack h sub) (B r) 1 2 rfl
  simp only [Nat.choose_one_right,sr,card_sdiff_of_subset (h.sub r mr),k] at q
  have y := sum_le_sum (s:=J)
    (f:=fun i => 4*(B i).card+(B i ∩ B r).card)
    (g:=fun i => 16+(B i ∩ B r).card*(B i \ B r).card.choose 2) (by
      intro i mi
      have v := a _ mi
      have u := bx _ mi
      rw [← card_sdiff_add_card_inter (B i) (B r)]
      generalize (B i ∩ B r).card=m at v ⊢
      generalize (B i \ B r).card=n at u ⊢
      interval_cases m <;> interval_cases n <;> decide)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,jc] at y
  have low := sum_le_sum (s:=B r) (fun x mx => l x (h.sub _ mr mx))
  rw [sum_const,smul_eq_mul,sr,sumLoads,← add_sum_erase _ _ mr,inter_self,sr] at low
  simp_rw [inter_comm (B r)] at low
  unfold weight J at t
  unfold J at y q
  norm_num [Nat.choose] at q
  omega
end G30
