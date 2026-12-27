import Reindex5
open Finset Z R2
namespace F5

theorem achieve {A : M} {S : Finset V} {i : V} {n : ℕ} {H D : Bucket} {G : Bins}
    (f : Free A) (ag : Agrees n H D) (p : Present n S (sys A i S) H)
    (h : Exhausts D G) (t : valid D G) :
    extra A i S ≤ 29-S.card+G.length := by
  obtain ⟨e,inj,onto,ids,both⟩ := mapped ag p
  apply limitOutside f t (e:=e)
  refine ⟨inj,ids,?_⟩
  intro j mj big
  obtain ⟨x,b,eq⟩ := packBits 28 (fun a => decide (e a ∈ out A i j))
  have ex : (mask x).image e = out A i j := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
      obtain ⟨m,hx⟩ := mem_filter.mp ma
      exact of_decide_eq_true ((eq a (mem_range.mp m)).symm.trans hx)
    · intro hy
      have m : y ∈ (range 28).image e := by
        rw [onto]
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩
      obtain ⟨a,ma,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem e (mem_filter.mpr ⟨ma,(eq a (mem_range.mp ma)).trans (decide_eq_true hy)⟩)
  have sz := congrArg Finset.card ex
  rw [card_image_of_injOn (s:=mask x) (inj.mono (show mask x ⊆ range 28 from filter_subset _ _))] at sz
  have l (z) (mz : z ∈ D) (w) (mw : w ∈ D) (lt : z<w) :
      (mask (x &&& (z &&& w))).card ≤ 2 := by
    obtain ⟨a,ma,c,mc,ne,sa,sc⟩ := both z mz w mw lt
    have u : (mask (x &&& (z &&& w))).image e ⊆ out A i j ∩ out A i a ∩ out A i c := by
      intro y my
      obtain ⟨r,mr,rfl⟩ := mem_image.mp my
      simp only [mask,mem_filter,Nat.testBit_and,Bool.and_eq_true] at mr
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨ex ▸ (mem_image_of_mem e (show r ∈ mask x from
        mem_filter.mpr ⟨mr.1,mr.2.1⟩)),sa (mem_image_of_mem e (mem_filter.mpr ⟨mr.1,mr.2.2.1⟩))⟩,
        sc (mem_image_of_mem e (mem_filter.mpr ⟨mr.1,mr.2.2.2⟩))⟩
    rw [← card_image_of_injOn (s:=mask (x &&& (z &&& w))) (inj.mono (show mask (x &&& (z &&& w)) ⊆ range 28 from filter_subset _ _))]
    exact (card_le_card u).trans (triple A f i j a c
      (ne_of_mem_of_not_mem ma (mem_compl.mp mj)).symm
      (ne_of_mem_of_not_mem mc (mem_compl.mp mj)).symm ne)
  obtain ⟨u,L,mL,mx⟩ := h x b (by omega) l
  exact ⟨by omega,L,mL,x,mx,ex.subset⟩
end F5
