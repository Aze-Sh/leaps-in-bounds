import Strong
import Inside29
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem no11Weak (start : Closed []) (strong : HighClosed []) (h : Pack X I B) (hx : X.card=11)
    (hi : I.card=29) (low : ∀ x ∈ X, 6 ≤ load I B x) (sm : ∀ i ∈ I, (B i).card ≤ 5) : weight I B < 121 := by
  by_contra! bad
  let P := I.filter fun i => (B i).card = 5
  let Q := I.filter fun i => (B i).card = 4
  have a := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 4 + if (B i).card=5 then 1 else 0)
    (by intro i mi; have := sm i mi; split <;> omega)
  have b := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 3 + 2*(if (B i).card=5 then 1 else 0) + (if (B i).card=4 then 1 else 0))
    (by intro i mi; have := sm i mi; split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at a b
  change weight I B ≤ I.card*4+P.card at a
  change weight I B ≤ I.card*3+2*P.card+Q.card at b
  let e : X ≃ V := Fintype.equivFinOfCardEq (by simp [hx])
  let f : α → V := fun x => if m : x ∈ X then e ⟨x,m⟩ else 0
  have inj : Set.InjOn f ↑X := by
    intro x mx y my ee
    simp only [f,dif_pos (show x ∈ X from mx),dif_pos (show y ∈ X from my)] at ee
    exact congrArg Subtype.val (e.injective ee)
  let H := fun i => (B i).image f
  have size (i) (mi : i ∈ I) : (H i).card = (B i).card :=
    card_image_of_injOn (inj.mono (h.sub i mi))
  have meet (i) (mi : i ∈ I) (j) (mj : j ∈ I) (ne : i ≠ j) : (H i ∩ H j).card ≤ 2 := by
    unfold H
    rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset (show (↑(B i) : Set α) ⊆ ↑X from h.sub i mi) (h.sub j mj)))]
    exact card_image_le.trans (h.meet i mi j mj ne)
  have block (k : ℕ) (hk : 3 ≤ k) (J : Finset ι) (he : J=I.filter (fun i => (B i).card=k)) :
      Apart (J.image H) ∧ (∀ u ∈ J.image H, u.card=k) ∧ (J.image H).card=J.card := by
    subst J
    refine ⟨?_,?_,card_image_of_injOn ?_⟩
    · intro u mu v mv ne
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
      exact meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 (fun e => ne (congrArg H e))
    · intro u mu
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      exact (size _ (mem_filter.mp mi).1).trans (mem_filter.mp mi).2
    · intro i mi j mj eq
      by_contra ne
      obtain ⟨l,v⟩ := mem_filter.mp mi
      have t := meet i l j (mem_filter.mp mj).1 ne
      rw [← eq,inter_self,size i l,v] at t
      omega
  obtain ⟨ap,sp,cp⟩ := block 5 (by decide) P rfl
  obtain ⟨aq,sq,cq⟩ := block 4 (by decide) Q rfl
  have cross : ∀ x ∈ Q.image H, ∀ y ∈ P.image H, (x ∩ y).card ≤ 2 := by
    intro u mu v mv
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
    obtain ⟨li,ci⟩ := mem_filter.mp mi
    obtain ⟨lj,cj⟩ := mem_filter.mp mj
    exact meet i li j lj (by rintro rfl; omega)
  have sub : P.card ≤ 5 := by
    by_contra! x
    exact start _ _ ⟨ap,aq,cross,sp,sq,by omega,by omega⟩ id Function.injective_id (by simp)
  have norm (i) (mi : i ∈ I) : 4 ≤ (B i).card := by
    by_contra! l
    let g j := 4+if (B j).card=5 then 1 else 0
    have gt := sum_lt_sum (s:=I) (f:=fun j => (B j).card) (g:=g)
      (by intro j mj; have := sm j mj;unfold g;split <;> omega)
      ⟨i,mi,by unfold g;omega⟩
    unfold g at gt
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at gt
    change weight I B < I.card*4+P.card at gt
    omega
  apply strong (P.image H) (Q.image H) _ id Function.injective_id (by simp)
  refine ⟨ap,aq,cross,sp,sq,by omega,by omega,?_⟩
  intro x
  let z := e.symm x
  have c := low _ z.property
  have rr := exists_mem_notMem_of_card_lt_card (show P.card < (I.filter (z.val ∈ B ·)).card by
    unfold load at c
    omega)
  obtain ⟨i,mi,no⟩ := rr
  obtain ⟨li,vi⟩ := mem_filter.mp mi
  have s4 : (B i).card=4 := by
    have := norm i li
    have := sm i li
    by_contra ne
    exact no (mem_filter.mpr ⟨li,by omega⟩)
  refine ⟨H i,mem_image_of_mem _ (show i ∈ Q from mem_filter.mpr ⟨li,s4⟩),?_⟩
  exact mem_image.mpr ⟨z.val,vi,by simp [f,z.property,z]⟩
end Z
