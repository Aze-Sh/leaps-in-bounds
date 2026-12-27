import Bundle28
import Cover28
open Finset Z R2
namespace G28
open F5 (Bucket Bins Present pop conflicts has3)
open Even (Legal Firm Reward)

set_option maxHeartbeats 2000000
theorem large27 {x : ℕ} (bx : x<2^27) (cl : has3 x) : 3 ≤ (mask x).card := by
  rw [← masksEq bx]
  exact F5.large (bx.trans (by decide)) cl

def Avoid (n t : ℕ) (H : Bucket) : Prop :=
  ∀ (A : Mat28), Free A → ∀ i, (row A i).card=n → ∀ g : Pt → F5.V, Set.InjOn g ↑(row A i) →
    Present n ((row A i).image g) (project A i (row A i) g) H →
    extra A i (row A i) ≤ t

theorem exclude {n t : ℕ} {H D Y : Bucket} (ag : HOK n H D [])
    (h : Exhausts D Y) (pf : Reward n D Y t) : Avoid n t H := by
  intro A f i k label hlabel r
  let S := row A i
  obtain ⟨e,inj,onto,inc,pairs⟩ := projectRows hlabel ag r
  let J := Sᶜ.filter (fun j => 11 ≤ (out A i j).card)
  have sz (u) : ((mask u).image e).card = (mask u).card :=
    card_image_of_injOn (inj.mono (show mask u ⊆ range 27 from filter_subset _ _))
  have meet (u v : ℕ) : (mask (u &&& v)).image e ⊆ (mask u).image e ∩ (mask v).image e := by
    rw [show mask (u &&& v) = mask u ∩ mask v by ext;simp [mask,Nat.testBit_and];tauto]
    exact image_inter_subset _ _ _
  have enc (j) (mj : j ∈ J) : ∃ x ∈ Y, x < 2^27 ∧ (mask x).image e = out A i j := by
    obtain ⟨x,v,eq⟩ := packBits 27 (fun a => decide (e a ∈ out A i j))
    obtain ⟨m,big⟩ := mem_filter.mp mj
    have ex : (mask x).image e = out A i j := by
      ext y
      constructor
      · intro hy
        obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
        obtain ⟨u,hx⟩ := mem_filter.mp ma
        exact of_decide_eq_true ((eq a (mem_range.mp u)).symm.trans hx)
      · intro hy
        have m : y ∈ (range 27).image e := by rw [onto];exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩
        obtain ⟨a,ma,rfl⟩ := mem_image.mp m
        exact mem_image_of_mem e (mem_filter.mpr ⟨ma,(eq a (mem_range.mp ma)).trans (decide_eq_true hy)⟩)
    refine ⟨x,h x v (by rw [← sz,ex];exact big) ?_,v,ex⟩
    intro z mz w mw lt
    obtain ⟨a,ma,c,mc,ne,sa,sc⟩ := pairs z mz w mw lt
    have u := (meet x (z &&& w)).trans (inter_subset_inter ex.subset
      ((meet z w).trans (inter_subset_inter sa.subset sc.subset)))
    rw [← inter_assoc] at u
    rw [← sz]
    exact (card_le_card u).trans (triple A f i j a c
      (ne_of_mem_of_not_mem ma (mem_compl.mp m)).symm
      (ne_of_mem_of_not_mem mc (mem_compl.mp m)).symm ne)
  choose! g mg bv gv using enc
  have legal : Legal D Y J g := by
    refine ⟨fun j mj => ⟨mg _ mj,(bv _ mj).trans (by decide : 2^27 < Quick.b)⟩,?_,?_⟩
    · intro j mj l ml ne
      apply Bool.eq_false_iff.mpr
      intro clash
      obtain ⟨z,mz,ht⟩ := List.any_eq_true.mp clash
      obtain ⟨p,mp,sub⟩ := inc z mz
      have bad := large27 (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt
        (show g j < 2^27 from bv _ mj))) ht
      have r := (meet (g j &&& g l) z).trans (inter_subset_inter
        ((meet (g j) (g l)).trans (inter_subset_inter (gv _ mj).subset (gv _ ml).subset)) sub.subset)
      have u := (card_le_card r).trans (triple A f i j l p ne
        (ne_of_mem_of_not_mem mp (mem_compl.mp (mem_filter.mp mj).1)).symm
        (ne_of_mem_of_not_mem mp (mem_compl.mp (mem_filter.mp ml).1)).symm)
      rw [sz] at u
      omega
    · intro j mj l ml p mp jl jp lp
      apply Bool.eq_false_iff.mpr
      intro clash
      have bad := large27 (Nat.and_lt_two_pow _ (show g p < 2^27 from bv _ mp)) clash
      have r := (meet (g j &&& g l) (g p)).trans (inter_subset_inter
        ((meet (g j) (g l)).trans (inter_subset_inter (gv _ mj).subset (gv _ ml).subset)) (gv _ mp).subset)
      have u := (card_le_card r).trans (triple A f i j l p jl jp lp)
      rw [sz] at u
      omega
  have firm : Firm D Y J g := by
    refine ⟨legal,?_⟩
    intro j mj l ml ne a eq
    apply Bool.eq_false_iff.mpr
    intro clash
    obtain ⟨z,mz,ht⟩ := List.any_eq_true.mp clash
    obtain ⟨p,mp,sub⟩ := inc z mz
    have bad := large27 (Nat.and_le_left.trans_lt (Nat.and_le_right.trans_lt (bv l ml))) ht
    have v : (mask a).image e ⊆ out A i j := by
      nth_rw 1 [← eq]
      exact (meet _ _).trans (inter_subset_right.trans (gv j mj).subset)
    have r := (meet (a &&& g l) z).trans (inter_subset_inter
      ((meet a (g l)).trans (inter_subset_inter v (gv _ ml).subset)) sub.subset)
    have u := (card_le_card r).trans (triple A f i j l p ne
      (ne_of_mem_of_not_mem mp (mem_compl.mp (mem_filter.mp mj).1)).symm
      (ne_of_mem_of_not_mem mp (mem_compl.mp (mem_filter.mp ml).1)).symm)
    rw [sz] at u
    omega
  have width : J.card ≤ 28-n := by
    have v := card_le_card (show J ⊆ Sᶜ from filter_subset _ _)
    rw [card_compl,Fintype.card_fin,show S.card=n from k] at v
    exact v
  have bnd := pf _ _ width firm
  have e1 (j) (mj : j ∈ J) : pop (g j) 28 - 10 = (out A i j).card-10 := by
    rw [F5.popMask,masksEq (bv _ mj),← sz,gv j mj]
  rw [sum_congr rfl e1] at bnd
  have endSum : (∑ j ∈ Sᶜ, ((out A i j).card-10)) = ∑ j ∈ J, ((out A i j).card-10) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j mj no
    have l : ¬ 11 ≤ (out A i j).card := fun g => no (mem_filter.mpr ⟨mj,g⟩)
    omega
  exact endSum.trans_le bnd
#print axioms exclude
end G28
