import Exterior339
open Finset Z R2
namespace Span
open F5 (mask pop popMask Bucket Present)
set_option maxHeartbeats 5200000
def Limit29 (n t : ℕ) (H : Bucket) : Prop :=
  ∀ (A : Mat30), Free A → Blank A → Blank (tr A) → ∀ i,i≠dummy → (row A i).card=n → ∀ g : Pt → F5.V, Set.InjOn g ↑(row A i) →
    Present n ((row A i).image g) (project A i (row A i) g) H →
    extra A i (row A i) ≤ (30-n)+t

theorem useOutside {n t : ℕ} {H D : Bucket} (ag : HOK n H D [])
    (pf : Worth D (29-n) (t+1)) : Limit29 n t H := by
  intro A f blank empty i ne k label hlabel r
  let S := row A i
  obtain ⟨e,inj,onto,inc,pairs⟩ := projectRows hlabel ne blank ag r
  have sz (u) : ((mask u).image e).card = (mask u).card :=
    card_image_of_injOn (inj.mono (show mask u ⊆ range 28 from filter_subset _ _))
  have meet (u v : ℕ) : (mask (u &&& v)).image e ⊆ (mask u).image e ∩ (mask v).image e := by
    rw [show mask (u &&& v) = mask u ∩ mask v by ext;simp [mask,Nat.testBit_and];tauto]
    exact image_inter_subset _ _ _

  have enc (j) : ∃ x < 2^28, (mask x).image e = out A i j := by
    obtain ⟨x,v,eq⟩ := packBits 28 (fun a => decide (e a ∈ out A i j))
    have ex : (mask x).image e = out A i j := by
      ext y
      constructor
      · intro hy
        obtain ⟨a,ma,rfl⟩ := mem_image.mp hy
        obtain ⟨u,hx⟩ := mem_filter.mp ma
        exact of_decide_eq_true ((eq a (mem_range.mp u)).symm.trans hx)
      · intro hy
        have m : y ∈ (range 28).image e := by rw [onto];exact mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_erase.mp hy).2 (noDummy blank _),
          mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩⟩
        obtain ⟨a,ma,rfl⟩ := mem_image.mp m
        exact mem_image_of_mem e (mem_filter.mpr ⟨ma,(eq a (mem_range.mp ma)).trans (decide_eq_true hy)⟩)

    exact ⟨x,v,ex⟩
  choose g bv gv using enc
  have clean : Ribbon.Clean D Sᶜ g := by
    refine ⟨fun j _ => bv j,?_,?_⟩
    · intro j mj l ml jl z mz
      obtain ⟨p,mp,sub⟩ := inc z mz
      have u := (meet (g j &&& g l) z).trans (inter_subset_inter
        ((meet (g j) (g l)).trans (inter_subset_inter (gv j).subset (gv l).subset)) sub.subset)
      rw [← sz]
      exact (card_le_card u).trans (triple A f i j l p jl
        (ne_of_mem_of_not_mem mp (mem_compl.mp mj)).symm
        (ne_of_mem_of_not_mem mp (mem_compl.mp ml)).symm)
    · intro j mj l ml p mp jl jp lp
      have u := (meet (g j &&& g l) (g p)).trans (inter_subset_inter
        ((meet (g j) (g l)).trans (inter_subset_inter (gv j).subset (gv l).subset)) (gv p).subset)
      rw [← sz]
      exact (card_le_card u).trans (triple A f i j l p jl jp lp)
  have good (j) (mj : j ∈ Sᶜ) : Eligible D (g j) := by
    intro z mz w mw lt
    obtain ⟨a,ma,c,mc,ne,sa,sc⟩ := pairs z mz w mw lt
    have u := (meet (g j) (z &&& w)).trans (inter_subset_inter (gv j).subset
      ((meet z w).trans (inter_subset_inter sa.subset sc.subset)))
    rw [← inter_assoc] at u
    rw [← sz]
    exact (card_le_card u).trans (triple A f i j a c
      (ne_of_mem_of_not_mem ma (mem_compl.mp mj)).symm
      (ne_of_mem_of_not_mem mc (mem_compl.mp mj)).symm ne)
  have m : Sᶜ.card=30-n := by rw [card_compl,Fintype.card_fin,show S.card=n from k]
  have ds : dummy ∈ Sᶜ := mem_compl.mpr (by
    intro ht
    have z : i∈row (tr A) dummy := by simpa [S,row,tr] using ht
    rw [empty] at z
    exact notMem_empty _ z)
  have l : ((Sᶜ).erase dummy).card=29-n := by
    rw [card_erase_of_mem ds,m];omega
  have sub : (Sᶜ).erase dummy ⊆ Sᶜ := erase_subset _ _
  have z := pf _ g l ⟨restrict clean sub,fun r mr => good r (sub mr)⟩
  have spare : pop (g dummy) 28=0 := by
    rw [popMask,←sz,gv]
    rw [out,show row (tr A) dummy=∅ from empty]
    simp
  have t : (∑ j∈Sᶜ,(pop (g j) 28-10)) ≤ (30-n)+t := by
    rw [←add_sum_erase _ _ ds,spare,Nat.zero_sub,zero_add]
    have : 0<30-n := by rw [←m];exact card_pos.mpr ⟨dummy,ds⟩
    exact z.trans (by omega)
  have e1 (j) (_ : j ∈ Sᶜ) : pop (g j) 28 - 10 = (out A i j).card-10 := by
    rw [popMask,← sz,gv j]
  rw [sum_congr rfl e1] at t
  exact t

#print axioms useOutside
end Span
