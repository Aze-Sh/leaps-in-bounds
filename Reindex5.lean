import ScreenSound
open Finset Z R2
namespace F5
set_option maxHeartbeats 2000000
abbrev Family := Finset (Finset V)
def decode (n x : ℕ) := (univ : Finset (Fin n)).filter fun j => x.testBit j.val
def rel {n : ℕ} (f : Fin n → V) (x : ℕ) := (decode n x).image f
def Labels {n : ℕ} (S : Finset V) (f : Fin n → V) := Function.Injective f ∧ ∀ j, f j ∈ S
def Present (n : ℕ) (S : Finset V) (F : Family) (H : Bucket) :=
  ∃ f : Fin n → V, Labels S f ∧ ∀ u ∈ H, rel f u ∈ F

def sys (A : M) (i : V) (S : Finset V) := (univ.erase i).image fun j => S ∩ row A j
def Agrees (n : ℕ) (H D : Bucket) :=
  decide (H.length=28) && decide H.Nodup && H.all (fun u => decide (u < 2^n)) &&
  decide (D.length=n) && (List.range 28).all (fun a => (List.range n).all fun j =>
     !(D.getD j 0).testBit a || (H.getD a 0).testBit j)
theorem getEq {H : Bucket} {i : ℕ} (h : i < H.length) : H.getD i 0=H[i] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h];rfl

theorem relInj {n x y : ℕ} {f : Fin n → V} (inj : Function.Injective f)
    (a : x < 2^n) (b : y < 2^n) (eq : rel f x=rel f y) : x=y := by
  have s : decode n x=decode n y := image_injective inj eq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < n
  · have e : (⟨j,h⟩ : Fin n) ∈ decode n x ↔ ⟨j,h⟩ ∈ decode n y := by rw [s]
    simpa [decode] using e
  have r := Nat.pow_le_pow_right (n:=2) (by decide) (show n ≤ j by omega)
  rw [Nat.testBit_lt_two_pow (a.trans_le r),Nat.testBit_lt_two_pow (b.trans_le r)]

theorem mapped {A : M} {S : Finset V} {i : V} {n : ℕ} {H D : Bucket}
    (ag : Agrees n H D) (p : Present n S (sys A i S) H) :
    ∃ e : ℕ → V, Set.InjOn e (↑(range 28) : Set ℕ) ∧ (range 28).image e=univ.erase i ∧
      (∀ z ∈ D, ∃ j ∈ S, (mask z).image e ⊆ out A i j) ∧
      (∀ z ∈ D, ∀ w ∈ D, z<w → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (mask z).image e ⊆ out A i a ∧ (mask w).image e ⊆ out A i b) := by
  obtain ⟨f,⟨inj,into⟩,pf⟩ := p
  simp only [Agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ag
  obtain ⟨⟨⟨⟨len,nd⟩,small⟩,dl⟩,bits⟩ := ag
  have rows (r : ℕ) (hr : r ∈ range 28) : ∃ j ∈ univ.erase i, S ∩ row A j=rel f (H.getD r 0) := by
    rw [getEq (show r < H.length by rw [len];exact mem_range.mp hr)]
    exact mem_image.mp (pf _ (List.getElem_mem _))
  choose! e me re using rows
  have ie : Set.InjOn e (↑(range 28) : Set ℕ) := by
    intro a ma b mb h
    have u := re a ma
    rw [h,re b mb] at u
    rw [getEq (show b<H.length by rw [len];exact mem_range.mp mb),
        getEq (show a<H.length by rw [len];exact mem_range.mp ma)] at u
    exact (nd.getElem_inj_iff.mp (relInj inj (small _ (List.getElem_mem _)) (small _ (List.getElem_mem _)) u)).symm
  have mp (z) (mz : z ∈ D) : ∃ x : Fin n, D.getD x.val 0 = z ∧ (mask z).image e ⊆ out A i (f x) := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mz
    have jn : j<n := by omega
    refine ⟨⟨j,jn⟩,getEq hj,?_⟩
    intro y my
    obtain ⟨r,mr,rfl⟩ := mem_image.mp my
    obtain ⟨hr,h⟩ := mem_filter.mp mr
    have g := bits r (mem_range.mp hr) j jn
    rw [getEq hj,h] at g
    have m : f ⟨j,jn⟩ ∈ S ∩ row A (e r) := by
      rw [re r hr]
      apply mem_image_of_mem
      exact mem_filter.mpr ⟨mem_univ _,by simpa using g⟩
    exact mem_erase.mpr ⟨(mem_erase.mp (me r hr)).1,by simpa [row,tr] using (mem_inter.mp m).2⟩
  refine ⟨e,ie,eq_of_subset_of_card_le (image_subset_iff.mpr me) ?_,?_,?_⟩
  · rw [card_image_of_injOn ie];simp
  · intro z mz
    obtain ⟨x,_,t⟩ := mp _ mz
    exact ⟨_,into x,t⟩
  · intro z mz w mw lt
    obtain ⟨x,hx,tx⟩ := mp _ mz
    obtain ⟨y,hy,ty⟩ := mp _ mw
    exact ⟨_,into x,_,into y,fun eq => lt.ne (hx.symm.trans ((congrArg (fun j : Fin n => D.getD j.val 0) (inj eq)).trans hy)),tx,ty⟩
end F5
