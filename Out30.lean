import Transport30
open Finset Z R2
namespace G30
open F5 (Bucket Bins pop)
set_option maxHeartbeats 2600000

def GoodExterior (A : Mat30) (i : Pt) (S : Finset Pt) :=
  S=row A i ∧ (∀ j, d (tr A) j ≤ 13) ∧
  (∀ j, d (tr A) j=11 → ∀ b, j≠b →
    4 ≤ (row (tr A) b ∩ row (tr A) j).card ∧ (row (tr A) b ∩ row (tr A) j).card ≤ 5)

theorem outside {A : Mat30} {S : Finset Pt} {i : Pt} {n : ℕ}
    {g : Pt → F5.V} {H D E Y : Bucket} {G : Bins}
    (f : Free A) (sub : S ⊆ row A i) (hg : Set.InjOn g ↑S)
    (ag : HOK n H D E) (p : F5.Present n (S.image g) (project A i S g) H)
    (all : Exhausts D E Y) (safe : Weigh D Y G) (r : E≠[] → GoodExterior A i S) :
    extra A i S ≤ 30-S.card+G.length := by
  obtain ⟨e,inj,onto,inc,pairs⟩ := projectRows hg ag p
  apply colorLimit f safe inj (fun z mz => ?_)
  · intro j mj big
    obtain ⟨x,b,eq⟩ := packBits 29 (fun a => decide (e a ∈ out A i j))
    have ex : (mask x).image e = out A i j := by
      ext y
      constructor
      · intro hy
        obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
        obtain ⟨m,hx⟩ := mem_filter.mp ma
        exact of_decide_eq_true ((eq a (mem_range.mp m)).symm.trans hx)
      · intro hy
        have m : y ∈ (range 29).image e := by
          rw [onto]
          exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩
        obtain ⟨a,ma,rfl⟩ := mem_image.mp m
        exact mem_image_of_mem e (mem_filter.mpr ⟨ma,(eq a (mem_range.mp ma)).trans (decide_eq_true hy)⟩)
    have sz (u) : ((mask u).image e).card = (mask u).card :=
      card_image_of_injOn (inj.mono (show mask u ⊆ range 29 from filter_subset _ _))
    have xe := sz x
    rw [ex] at xe
    have meet (u v : ℕ) : (mask (u &&& v)).image e = (mask u).image e ∩ (mask v).image e := by
      rw [show mask (u &&& v) = mask u ∩ mask v by ext; simp [mask,Nat.testBit_and];tauto]
      exact image_inter_of_injOn _ _ (inj.mono (Set.union_subset (filter_subset _ _) (filter_subset _ _)))
    refine ⟨x,all x b (by omega) ?_ ?_ ?_,ex⟩
    · intro z mz w mw lt
      obtain ⟨a,ma,c,mc,ne,sa,sc⟩ := pairs z mz w mw lt
      rw [← sz,meet,meet,ex,sa,sc,← inter_assoc]
      exact triple A f i j a c (ne_of_mem_of_not_mem ma (mem_compl.mp mj)).symm
        (ne_of_mem_of_not_mem mc (mem_compl.mp mj)).symm ne
    · intro nz
      rw [← xe]
      exact (card_le_card (erase_subset _ _)).trans ((r nz).2.1 _)
    · intro z mz
      have v := r (by rintro rfl; simp at mz)
      simp only [HOK,Bool.and_eq_true,List.all_eq_true] at ag
      obtain ⟨mD,s⟩ := ag.2 z mz
      obtain ⟨a,ma,t⟩ := inc z (List.contains_iff.mp mD)
      have hi : i ∈ row (tr A) a := by simpa [row,tr] using sub ma
      have k : d (tr A) a=11 := by
        have m : pop z 29=10 := beq_iff_eq.mp s
        rw [popMask,← sz,t,out] at m
        rw [d,← card_erase_add_one hi,m]
      have q : i ∉ row (tr A) j := by
        have k := mem_compl.mp mj
        rw [v.1] at k
        simpa [row,tr] using k
      have u : out A i j ∩ out A i a = row (tr A) j ∩ row (tr A) a := by
        ext y
        simp only [out,mem_inter,mem_erase]
        have p : y ∈ row (tr A) j → y≠i := fun m => ne_of_mem_of_not_mem m q
        tauto
      rw [← sz,meet,ex,t,u]
      exact v.2.2 _ k _ (ne_of_mem_of_not_mem ma (mem_compl.mp mj))
  · obtain ⟨a,ma,t⟩ := inc z mz
    exact ⟨a,ma,t.subset⟩
end G30
