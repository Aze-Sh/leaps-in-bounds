import Heavy5
import R2Outside
open Finset Z R2
namespace D310
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
abbrev U := Fin 28
variable {X I L : Finset U} {B : U→Finset U}

/-- Add one incidence. Each new forbidden triple can be repaired by deleting
the same point in its other block. At most three repairs are needed. -/
theorem repaired (h : Pack X I B) (hx : X.card=12) (ls : L⊆I) (lc : L.card=9)
    (lin : ∀ j∈L,∀ k∈L,j≠k→(B j ∩ B k).card≤1)
    {m y : U} (mm : m∈L) (xy : y∈X) (no : y∉B m) (sz : (B m).card=3)
    (four : ∀ j∈L.erase m,(B j).card=4)
    (ready : ∀ j∈L.erase m,(B j ∩ insert y (B m)).card≤1) :
    weight I B ≤ I.card*4+6 := by
  let bad := I.filter fun j=> j≠m ∧ y∈B j ∧ (B j ∩ B m).card=2
  have limit : bad.card≤3 := by
    have u : bad.card≤(powersetCard 2 (B m)).card := by
      apply card_le_card_of_injOn (fun j=>B j ∩ B m)
      · intro j mj
        exact mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp mj).2.2.2⟩
      intro j mj k mk e
      obtain ⟨sj,_,yj,xj⟩ := mem_filter.mp mj
      obtain ⟨sk,_,yk,_⟩ := mem_filter.mp mk
      by_contra ne
      have sub : insert y (B j ∩ B m)⊆B j ∩ B k := by
        refine insert_subset (mem_inter.mpr ⟨yj,yk⟩) (subset_inter inter_subset_left ?_)
        change B j ∩ B m=B k ∩ B m at e
        rw [e]
        exact inter_subset_left
      have w := (card_le_card sub).trans (h.meet _ sj _ sk ne)
      rw [card_insert_of_notMem (fun r=>no (mem_inter.mp r).2),xj] at w
      omega
    rw [card_powersetCard,sz] at u
    exact u
  let C j := if j=m then insert y (B m) else if j∈bad then (B j).erase y else B j
  have cm : C m=insert y (B m) := by simp [C]
  have cj (j : U) (ne : j≠m) : C j⊆B j := by
    unfold C
    rw [if_neg ne]
    split
    · exact erase_subset _ _
    exact Subset.refl _
  have ok (j : U) (mj : j∈I) (ne : j≠m) : (C j ∩ C m).card≤2 := by
    have d0 := h.meet j mj m (ls mm) ne
    rw [cm]
    by_cases a : y ∈ C j
    · have b : y∈B j := cj j ne a
      have e : (B j ∩ B m).card≠2 := by
        intro he
        have r : j∈bad := mem_filter.mpr ⟨mj,ne,b,he⟩
        simp [C,ne,r] at a
      have sub : C j ∩ insert y (B m) ⊆ insert y (B j ∩ B m) := by
        intro x mx
        obtain ⟨p,q⟩ := mem_inter.mp mx
        rcases mem_insert.mp q with same|v
        · exact mem_insert.mpr (Or.inl same)
        exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨cj j ne p,v⟩))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
    rw [inter_insert_of_notMem a]
    exact (card_le_card (inter_subset_inter (cj _ ne) (Subset.refl _))).trans d0
  have pk : Pack X I C := by
    constructor
    · intro j mj
      by_cases b : j=m
      · subst j;rw [cm];exact insert_subset xy (h.sub _ mj)
      exact (cj _ b).trans (h.sub _ mj)
    intro j mj k mk jk
    by_cases a : k=m
    · subst k; exact ok _ mj jk
    by_cases b : j=m
    · subst j;rw [inter_comm];exact ok _ mk a
    exact (card_le_card (inter_subset_inter (cj j b) (cj k a))).trans (h.meet j mj k mk jk)
  have clean (j : U) (mj : j∈L) (ne : j≠m) : C j=B j := by
    have n : j∉bad := by
      intro r
      have u := (mem_filter.mp r).2.2.2
      have t := lin j mj m mm ne
      omega
    simp [C,n,ne]
  have f4 (j) (mj : j∈L) : (C j).card=4 := by
    by_cases j0 : j=m
    · subst j;rw [cm,card_insert_of_notMem no,sz]
    rw [clean j mj j0]
    exact four j (mem_erase.mpr ⟨j0,mj⟩)
  have linC (j) (mj : j∈L) (k) (mk : k∈L) (jk : j≠k) : (C j ∩ C k).card≤1 := by
    by_cases j0 : j=m
    · subst j;rw [cm,clean k mk jk.symm,inter_comm]
      exact ready k (mem_erase.mpr ⟨jk.symm,mk⟩)
    by_cases k0 : k=m
    · subst k;rw [clean j mj jk,cm]
      exact ready j (mem_erase.mpr ⟨jk,mj⟩)
    rw [clean j mj j0,clean k mk k0]
    exact lin j mj k mk jk
  have budget := nineBudget pk hx ls lc f4 linC
  have point (j : U) (_ : j∈I) :
      (C j).card+(if j∈bad then 1 else 0) = (B j).card+(if j=m then 1 else 0) := by
    by_cases jm : j=m
    · subst j
      have u : m∉bad := by simp [bad]
      simp [cm,u,card_insert_of_notMem no]
    by_cases mb : j∈bad
    · have a := (mem_filter.mp mb).2.2.1
      simpa [C,jm,mb] using card_erase_add_one a
    simp [C,jm,mb]
  have tot := sum_congr (s₁:=I) rfl point
  rw [sum_add_distrib,sum_add_distrib,←card_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (show bad⊆I from filter_subset _ _),sum_ite_eq',if_pos (ls mm)] at tot
  unfold weight at *
  omega
#print axioms repaired
end D310
