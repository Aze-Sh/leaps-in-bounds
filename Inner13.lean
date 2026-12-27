import LinearFour
open Finset
namespace Sharp
open Z (Pack weight load)
variable {X I : Finset V} {B : V → Finset V}
set_option maxHeartbeats 1600000

theorem critical13 (h : Pack X I B) (hx : X.card=13) (hi : I.card=28)
    (w : 131 ≤ weight I B) :
    weight I B=131 ∧ ∃ i ∈ I, (B i).card=6 ∧ 2 ≤ ((B i).filter fun x => load I B x=9).card := by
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
  have lower : 9 ≤ J.card := by
    by_contra! bad
    have v := noSix123 (B:=A) hj yc hi (by omega) i mi
    omega
  have ll (y) (my : y ∈ X) : 9 ≤ load I B y := by have := l _ my;omega
  have sz : (B i).card=6 := by
    have p := sum_le_sum (s:=B i) (fun y my => ll _ (h.sub _ mi my))
    rw [sum_const,smul_eq_mul,Z.sumLoads,← add_sum_erase _ _ mi,inter_self] at p
    have v := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
      (fun j mj => h.meet _ mi _ (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mi,hi] at v
    have b := bi.trans (card_le_card (erase_subset _ _))
    omega
  have res := innerNine h hx hi w ll mi sz
  refine ⟨?_,i,mi,sz,res⟩
  obtain ⟨y,q⟩ := card_pos.mp (show 0 < ((B i).filter fun x => load I B x=9).card by omega)
  obtain ⟨ym,eq⟩ := mem_filter.mp q
  have min := l _ (h.sub i mi ym)
  by_contra ne
  have v := noSix123 (B:=A) hj yc hi (by omega) i mi
  omega

theorem cap13 (h : Pack X I B) (hx : X.card=13) (hi : I.card=28) : weight I B ≤ 131 := by
  by_contra! gt
  have := (critical13 h hx hi gt.le).1
  omega

theorem cap14 (h : Pack X I B) (hx : X.card=14) (hi : I.card=28) : weight I B ≤ 140 := by
  by_contra! gt
  have t := Z.grow h (u:=131) (by omega) (fun _ _ h0 hx0 => cap13 h0 hx0 hi)
  obtain ⟨x,mx,l⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have u := sum_le_sum l
  rw [sum_const,smul_eq_mul,hx,Z.loadTotal h.sub] at u
  let A i := (B i).erase x
  have e : weight I A + load I B x = weight I B := Z.weightErase x I B
  have yc : (X.erase x).card=13 := by rw [card_erase_of_mem mx,hx]
  obtain ⟨w,i,mi,_,res⟩ := critical13 (B:=A) (Z.packDelete h x) yc hi (by omega)
  obtain ⟨y,q⟩ := card_pos.mp (show 0 < ((A i).filter fun x => load I A x=9).card by omega)
  obtain ⟨ym,eq⟩ := mem_filter.mp q
  obtain ⟨ne,m⟩ := mem_erase.mp ym
  have v := l y (h.sub i mi m)
  have a : load I A y = load I B y := by simp [load,A,ne]
  omega
#print axioms cap14
end Sharp
