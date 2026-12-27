import SixLimit
open Finset Z R2
namespace Mark
variable {X I : Finset V} {B : V → Finset V}
set_option maxHeartbeats 1600000
theorem thirteen (h : Pack X I B) (hx : X.card=13) (hi : I.card=29) :
    weight I B ≤ 135 := by
  by_contra! w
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
  have lin : Sharp.Linear J A := by
    intro i mi j mj ne
    have p := h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne
    rw [show A i ∩ A j = (B i ∩ B j).erase x by ext; simp [A];tauto,
       card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp mi).2,(mem_filter.mp mj).2⟩)]
    omega
  obtain ⟨i,mi,bi⟩ := forcedSix (B:=A) hj yc hi (show J ⊆ I from filter_subset _ _) lin
    (by omega) (by omega)
  have lower : 10 ≤ J.card := by
    by_contra! bad
    have v := small12 (B:=A) hj yc hi (by omega) i mi
    omega
  have ll (y) (my : y ∈ X) : 10 ≤ load I B y := by have := l _ my;omega
  have sz : (B i).card=6 := by
    have p := sum_le_sum (s:=B i) (fun y my => ll _ (h.sub _ mi my))
    rw [sum_const,smul_eq_mul,Z.sumLoads,← add_sum_erase _ _ mi,inter_self] at p
    have v := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
      (fun j mj => h.meet _ mi _ (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mi,hi] at v
    have b := bi.trans (card_le_card (erase_subset _ _))
    omega

  exact sixLimit h hx hi w ll mi sz

theorem costLarge (A : M) (f : Free A) (i : P) (k : 13 ≤ d A i) : cost A i ≤ 10*d A i +5 := by
  have t := grow (packRow A f i) (u:=135) k (by
    intro S B h c
    obtain ⟨g,inj⟩ := G30.chooseTag (show S.card≤29 by omega)
    let D j := (B j).image g
    have q : Pack (S.image g) (univ.erase i) D := by
      refine ⟨fun j mj => image_subset_image (h.sub _ mj),?_⟩
      intro j mj l ml ne
      unfold D
      rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset (show (↑(B j) : Set P) ⊆ ↑S from h.sub j mj) (h.sub l ml)))]
      exact card_image_le.trans (h.meet _ mj _ ml ne)
    have e : weight (univ.erase i) D=weight (univ.erase i) B :=
      sum_congr rfl (fun j mj => card_image_of_injOn (inj.mono (h.sub j mj)))
    obtain ⟨C,pk,v,_⟩ := fixIndex q (by simp)
    rw [← e,← v]
    exact thirteen pk ((card_image_of_injOn inj).trans c) (by simp))
  change cost A i ≤ 135+(d A i-13)*(135/13) at t
  omega
#print axioms costLarge
end Mark
