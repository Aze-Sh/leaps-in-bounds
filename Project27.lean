import Independent
open Finset Z R2
namespace G27
open F5 (Bucket Bins decode getEq pop)
abbrev Pt := Fin 27
abbrev Mat27 := Z.Mat 27
def mask (x : ℕ) := (range 26).filter fun i => x.testBit i
theorem popMask (x : ℕ) : pop x 26 = (mask x).card := by
  rw [F5.countEq,mask,card_filter]
theorem masksEq {x : ℕ} (hx : x < 2^26) : F5.mask x = mask x := by
  ext i
  simp only [mask,F5.mask,mem_filter,mem_range]
  have t : x.testBit i = true → i<26 := by
    intro h
    by_contra! l
    have v := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) l))
    simp [v] at h
  exact ⟨fun m => ⟨t m.2,m.2⟩,fun m => ⟨by omega,m.2⟩⟩
set_option maxHeartbeats 2200000

def HOK (n : ℕ) (H D E : Bucket) :=
  decide (H.length=26) && decide H.Nodup && H.all (fun u => decide (u < 2^n)) &&
  decide (D.length=n) && (List.range 26).all (fun a => (List.range n).all fun j =>
    (D.getD j 0).testBit a == (H.getD a 0).testBit j) &&
  E.all (fun m => D.contains m && pop m 26 == 10)

def project (A : Mat27) (i : Pt) (S : Finset Pt) (g : Pt → F5.V) : F5.Family :=
  (univ.erase i).image fun j => (S ∩ row A j).image g

theorem projectRows {A : Mat27} {S : Finset Pt} {i : Pt} {n : ℕ}
    {g : Pt → F5.V} {H D E : Bucket} (hg : Set.InjOn g ↑S)
    (ag : HOK n H D E) (p : F5.Present n (S.image g) (project A i S g) H) :
    ∃ e : ℕ → Pt, Set.InjOn e (↑(range 26) : Set ℕ) ∧ (range 26).image e=univ.erase i ∧
      (∀ z ∈ D, ∃ j ∈ S, (mask z).image e = out A i j) ∧
      (∀ z ∈ D, ∀ w ∈ D, z<w → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (mask z).image e = out A i a ∧ (mask w).image e = out A i b) := by
  obtain ⟨f,⟨inj,into⟩,pf⟩ := p
  simp only [HOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ag
  obtain ⟨⟨⟨⟨⟨len,nd⟩,small⟩,dl⟩,bits⟩,_⟩ := ag
  have rows (r : ℕ) (hr : r ∈ range 26) :
      ∃ j ∈ univ.erase i, (S ∩ row A j).image g=F5.rel f (H.getD r 0) := by
    rw [getEq (show r<H.length by rw [len];exact mem_range.mp hr)]
    exact mem_image.mp (pf _ (List.getElem_mem _))
  choose! e me re using rows
  have ie : Set.InjOn e (↑(range 26) : Set ℕ) := by
    intro a ma b mb h
    have u := re a ma
    rw [h,re b mb] at u
    rw [getEq (show b<H.length by rw [len];exact mem_range.mp mb),
        getEq (show a<H.length by rw [len];exact mem_range.mp ma)] at u
    exact (nd.getElem_inj_iff.mp (F5.relInj inj (small _ (List.getElem_mem _)) (small _ (List.getElem_mem _)) u)).symm
  have onto : (range 26).image e=univ.erase i := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr me)
    rw [card_image_of_injOn ie];simp
  have mp (z) (mz : z ∈ D) : ∃ a ∈ S, ∃ j : Fin n, D.getD j.val 0=z ∧ g a=f j ∧
      (mask z).image e = out A i a := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mz
    have jn : j<n := by omega
    obtain ⟨a,ma,ga⟩ := mem_image.mp (into ⟨j,jn⟩)
    refine ⟨a,ma,⟨j,jn⟩,getEq hj,ga,?_⟩
    have inc (r) (mr : r ∈ range 26) : D[j].testBit r = true ↔ a ∈ row A (e r) := by
      have b := beq_iff_eq.mp (bits r (mem_range.mp mr) j jn)
      rw [getEq hj] at b
      have t : g a ∈ (S ∩ row A (e r)).image g ↔ a ∈ row A (e r) := by
        constructor
        · intro h
          obtain ⟨y,my,eq⟩ := mem_image.mp h
          rw [← hg (mem_inter.mp my).1 ma eq] <;> exact (mem_inter.mp my).2
        exact fun m => mem_image_of_mem g (mem_inter.mpr ⟨ma,m⟩)
      rw [b,← t,re _ mr,ga]
      simp [F5.rel,decode,inj.eq_iff]
    ext y
    constructor
    · intro hy
      obtain ⟨r,mr,rfl⟩ := mem_image.mp hy
      obtain ⟨m,h⟩ := mem_filter.mp mr
      exact mem_erase.mpr ⟨(mem_erase.mp (me r m)).1,by simpa [row,tr] using (inc r m).mp h⟩
    · intro hy
      have h : y ∈ (range 26).image e := by
        rw [onto];exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩
      obtain ⟨r,mr,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mr,(inc r mr).mpr
        (by simpa [row,tr] using (mem_erase.mp hy).2)⟩)
  refine ⟨e,ie,onto,?_,?_⟩
  · intro z mz
    obtain ⟨a,ma,_,_,_,t⟩ := mp _ mz
    exact ⟨a,ma,t⟩
  · intro z mz w mw lt
    obtain ⟨a,ma,x,hx,ex,tx⟩ := mp _ mz
    obtain ⟨b,mb,y,hy,ey,ty⟩ := mp _ mw
    refine ⟨a,ma,b,mb,?_,tx,ty⟩
    rintro rfl
    have k := inj (ex.symm.trans ey)
    rw [k,hy] at hx
    exact lt.ne hx.symm
end G27
