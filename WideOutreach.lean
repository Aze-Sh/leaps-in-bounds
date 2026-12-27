import WideCheckHeavy
import WideCoverFast
open Finset Z R2
namespace Wider
open F5 (Bucket Bins Present pop)
open G30 (mask popMask conflicts has3 Mat30 Pt project projectRows HOK)
set_option maxHeartbeats 2000000
def Avoid (n t : ℕ) (H : Bucket) : Prop :=
  ∀ (A : Mat30), Free A → ∀ i, (row A i).card=n → ∀ g : Pt → F5.V, Set.InjOn g ↑(row A i) →
    Present n ((row A i).image g) (project A i (row A i) g) H →
    extra A i (row A i) ≤ (30-n)+t

theorem exclude {n t : ℕ} {H D Y : Bucket} (ag : HOK n H D [])
    (h : Exhausts D Y) (pf : Passes D Y t) : Avoid n t H := by
  intro A f i k label hlabel r
  let S := row A i
  obtain ⟨e,inj,onto,inc,pairs⟩ := projectRows hlabel ag r
  let J := Sᶜ.filter (fun j => 12 ≤ (out A i j).card)
  have sz (u) : ((mask u).image e).card = (mask u).card :=
    card_image_of_injOn (inj.mono (show mask u ⊆ range 29 from filter_subset _ _))
  have meet (u v : ℕ) : (mask (u &&& v)).image e ⊆ (mask u).image e ∩ (mask v).image e := by
    rw [show mask (u &&& v) = mask u ∩ mask v by ext;simp [mask,Nat.testBit_and];tauto]
    exact image_inter_subset _ _ _
  have enc (j) (mj : j ∈ J) : ∃ x ∈ Y, x < b ∧ (mask x).image e = out A i j := by
    obtain ⟨x,v,eq⟩ := packBits 29 (fun a => decide (e a ∈ out A i j))
    obtain ⟨m,big⟩ := mem_filter.mp mj
    have ex : (mask x).image e = out A i j := by
      ext y
      constructor
      · intro hy
        obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
        obtain ⟨u,hx⟩ := mem_filter.mp ma
        exact of_decide_eq_true ((eq a (mem_range.mp u)).symm.trans hx)
      · intro hy
        have m : y ∈ (range 29).image e := by rw [onto];exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩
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
    refine ⟨fun j mj => ⟨mg _ mj,bv _ mj⟩,?_,?_⟩
    · intro j mj l ml ne
      apply Bool.eq_false_iff.mpr
      intro clash
      obtain ⟨z,mz,ht⟩ := List.any_eq_true.mp clash
      obtain ⟨p,mp,sub⟩ := inc z mz
      have bad := G30.large (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt
        (show g j < 2^29 from bv _ mj))) ht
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
      have bad := G30.large (Nat.and_lt_two_pow _ (show g p < 2^29 from bv _ mp)) clash
      have r := (meet (g j &&& g l) (g p)).trans (inter_subset_inter
        ((meet (g j) (g l)).trans (inter_subset_inter (gv _ mj).subset (gv _ ml).subset)) (gv _ mp).subset)
      have u := (card_le_card r).trans (triple A f i j l p jl jp lp)
      rw [sz] at u
      omega
  have bnd := pf _ _ legal
  have q := sum_le_sum (s:=Sᶜ) (f:=fun j => (out A i j).card-10)
    (g:=fun j => 1+if 12 ≤ (out A i j).card then pop (g j) 29-11 else 0) (by
      intro j mj
      split
      next v =>
        rw [popMask,← sz,gv _ (mem_filter.mpr ⟨mj,v⟩)];omega
      next => omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,← sum_filter,mul_one,
    show S.card=n from k] at q
  exact q.trans (Nat.add_le_add_left bnd _)
#print axioms exclude
end Wider
