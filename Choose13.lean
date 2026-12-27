import Mixed13
open F5 Finset
namespace K13
open Z (Pack weight load)
open Sharp (Linear linearFour)
variable {X I : Finset V} {B : V → Finset V}
set_option maxHeartbeats 2200000
theorem huge (h : Pack X I B) (hx : X.card=13)
    {i} (mi : i ∈ I) (big : 8 ≤ (B i).card) : weight I B ≤4*I.card+14 := by
  have u := Z.lin (Z.restrictPack h (erase_subset i I)) (h.sub _ mi) 1 4 0 1 (fun _ => 0)
    (by
      intro j mj
      obtain ⟨ne,m⟩ := mem_erase.mp mj
      have p := h.meet j m i mi ne
      have a := card_le_card (sdiff_subset_sdiff (h.sub j m) (Subset.refl (B i)))
      rw [card_sdiff_of_subset (h.sub i mi)] at a
      have e := card_sdiff_add_card_inter (B j) (B i)
      have b : (B j \ B i).card≤5 := by omega
      generalize (B j \ B i).card=v at b e ⊢
      interval_cases v <;> norm_num [Nat.choose] <;> omega)
  have ec : weight I B=(B i).card+weight (I.erase i) B := (add_sum_erase I _ mi).symm
  have lo := card_pos.mpr (show I.Nonempty from ⟨i,mi⟩)
  have cap := (card_le_card (h.sub _ mi)).trans hx.le
  rw [sum_const_zero,card_erase_of_mem mi,hx] at u
  generalize (B i).card=v at big cap ec u
  interval_cases v <;> norm_num [Nat.choose] at u <;> omega

theorem point (h : Pack X I B) (hx : X.card=13) (sm : ∀ i ∈ I,(B i).card≤7)
    (big : ∃ i ∈ I,6 ≤ (B i).card) :
    ∃ x ∈ X, (∃ i ∈ I,x ∈ B i ∧ 6 ≤ (B i).card) ∧ ∀ j ∈ I, ((B j).erase x).card≤6 := by
  by_cases z : ∃ i ∈ I,(B i).card=7
  · obtain ⟨i,mi,ci⟩ := z
    by_cases w : ∃ j ∈ I,j≠i ∧ (B j).card=7
    · obtain ⟨j,mj,ji,cj⟩ := w
      have un : B i ∪ B j ⊆ X := union_subset (h.sub i mi) (h.sub j mj)
      have c := card_union_add_card_inter (B i) (B j)
      have meet := h.meet i mi j mj ji.symm
      have b := card_le_card un
      obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (B i ∩ B j).card by omega)
      obtain ⟨xi,xj⟩ := mem_inter.mp mx
      refine ⟨x,h.sub _ mi xi,⟨i,mi,xi,by omega⟩,?_⟩
      intro k mk
      by_cases eqi : k=i
      · rw [eqi,card_erase_of_mem xi,ci]
      by_cases eqj : k=j
      · rw [eqj,card_erase_of_mem xj,cj]
      have t := card_sdiff_add_card_inter (B k) (B i ∪ B j)
      have a := card_le_card (sdiff_subset_sdiff (h.sub _ mk) (Subset.refl (B i ∪ B j)))
      rw [card_sdiff_of_subset un] at a
      rw [inter_union_distrib_left] at t
      have v := card_union_le (B k ∩ B i) (B k ∩ B j)
      have y := h.meet k mk i mi eqi
      have l := h.meet k mk j mj eqj
      exact card_erase_le.trans (by omega)
    obtain ⟨x,mx⟩ := card_pos.mp (show 0<(B i).card by omega)
    refine ⟨x,h.sub i mi mx,⟨i,mi,mx,by omega⟩,?_⟩
    intro j mj
    by_cases e : j=i
    · rw [e,card_erase_of_mem mx,ci]
    have q : (B j).card≠7 := fun t => w ⟨_,mj,e,t⟩
    have := sm _ mj
    exact card_erase_le.trans (by omega)
  obtain ⟨i,mi,c⟩ := big
  obtain ⟨x,mx⟩ := card_pos.mp (show 0<(B i).card by omega)
  refine ⟨x,h.sub _ mi mx,⟨i,mi,mx,c⟩,?_⟩
  intro j mj
  have q : (B j).card≠7 := fun e => z ⟨j,mj,e⟩
  have := sm _ mj
  exact card_erase_le.trans (by omega)

theorem withoutPoint (h : Pack X I B) (hx : X.card=13)
    (large : ∀ i ∈ I, 5 ≤ (B i).card)
    {x} (mx : x ∈ X) (sm : ∀ j ∈ I, ((B j).erase x).card≤6) :
    weight I B ≤ 4*I.card+18 ∨
      (8 ≤ load I B x ∧ ∀ j ∈ I, x ∈ B j → (B j).card=5) := by
  let D (i) := (B i).erase x
  let J := I.filter (x ∈ B ·)
  have js : J ⊆ I := filter_subset _ _
  have ax : (X.erase x).card=12 := by rw [card_erase_of_mem mx,hx]
  have hp : Pack (X.erase x) I D := Z.packDelete h x
  have big (i) (mi : i ∈ J) : 4≤(D i).card := by
    have := large _ (js mi)
    rw [show D i=(B i).erase x from rfl,card_erase_of_mem (mem_filter.mp mi).2]
    omega
  have lin : Linear J D := by
    intro i mi j mj ne
    have p := h.meet i (js mi) j (js mj) ne
    rw [show D i ∩ D j = (B i ∩ B j).erase x by ext;simp [D];tauto,
      card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp mi).2,(mem_filter.mp mj).2⟩)]
    omega
  have a := mix hp ax sm js big lin
  have e : weight I D + J.card=weight I B := Z.weightErase x I B
  by_cases low : J.card≤7
  · left
    by_cases full : 4*I.card+12≤weight I D
    · have := a.2 full;omega
    omega
  right
  refine ⟨show 8≤J.card by omega,?_⟩
  intro j mj xj
  have one : {j} ⊆ J := singleton_subset_iff.mpr (mem_filter.mpr ⟨mj,xj⟩)
  obtain ⟨L,a,b,c⟩ := exists_subsuperset_card_eq one (by simp : ({j} : Finset V).card≤8)
    (show 8≤J.card by omega)
  have v := linearFour hp ax (b.trans js) c (fun i mi => big _ (b mi))
    (fun i mi l ml => lin _ (b mi) _ (b ml)) j (a (mem_singleton_self _))
  rw [show D j=(B j).erase x from rfl,card_erase_of_mem xj] at v
  omega
#print axioms withoutPoint
end K13
