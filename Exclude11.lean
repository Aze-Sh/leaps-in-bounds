import Heavy11
open Finset Z R2 G28
open F5 (Bucket Bins Present pop conflicts has3)
open Even (Legal Firm Reward)
namespace Bit11
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

def Avoid (H : Bucket) := ∀ (A : Mat28), Free A → total A=311 →
  2≤(∑ j,(11-d (tr A) j)) → ∀ i, (row A i).card=11 → cost A i=113 →
  ∀ g : Pt→F5.V,Set.InjOn g ↑(row A i) →
  Present 11 ((row A i).image g) (project A i (row A i) g) H →
  extra A i (row A i)≤16

theorem both (u v : ℕ) : mask (u &&& v) = mask u ∩ mask v := by
  ext;simp [mask,Nat.testBit_and];tauto

theorem exclude {H D Y : Bucket} {solid : Bool} (ag : HOK 11 H D [])
    (h : Exhausts D Y) (pf : Enough D Y solid) (warm : solid=true→loaded D) : Avoid H := by
  intro A f mass deficit i k wt label hlabel r
  let S := row A i
  obtain ⟨e,inj,onto,inc,pairs⟩ := projectRows hlabel ag r
  let J := Sᶜ.filter (fun j => 11 ≤ (out A i j).card)
  have sz (u) : ((mask u).image e).card = (mask u).card :=
    card_image_of_injOn (inj.mono (show mask u ⊆ range 27 from filter_subset _ _))
  have meet (u v : ℕ) : (mask (u &&& v)).image e ⊆ (mask u).image e ∩ (mask v).image e := by
    rw [both]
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

  have ask (hs : solid=true) : ∃ j∈J, 12≤pop (g j) 28 := by
    have c := markedHigh (warm hs) k inj inc
    obtain ⟨j,mj,v⟩ := needTall (A:=A) (i:=i) k wt mass deficit c
    have u : j∈J := mem_filter.mpr ⟨mj,by omega⟩
    refine ⟨j,u,?_⟩
    rw [F5.popMask,masksEq (bv _ u),←sz,gv _ u]
    exact v
  have bnd := pf J g firm ask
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

def All : Prop := ∀ s∈G28.eleven,Avoid s

theorem finish (all : All) {A : Mat28} (f : Free A) (m : total A=311)
    (deficit : 2≤∑ j,(11-d (tr A) j)) (i : Pt) (k : d A i=11)
    (l : ∀ j∈row A i,8≤d (tr A) j) : cost A i≤112 := by
  have z := nonneg A (by decide) (by decide) f i
  rw [bill,money,R2.b,k] at z
  by_contra! bad
  have wt : cost A i=113 := by omega
  obtain ⟨X,I,B,p,c,sz,w,lab,r,load⟩ := G28.tag A f i
  obtain ⟨s,ms,t⟩ := G28.basis11 Pass28.allCases X I B p (c.trans k) sz (w.trans wt) (by
    intro _ x mx
    rw [lab] at mx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have u := load _ mj
    have b := l _ mj
    omega)
  rw [lab,r] at t
  have q := all _ ms A f m deficit i k wt Fin.castSucc (Fin.castSucc_injective _).injOn t
  have a := splitMass A i (row A i)
  rw [m,k,occCost,wt,show (row A i).card=11 from k] at a
  omega
#print axioms exclude
#print axioms finish
end Bit11
