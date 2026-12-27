import System5
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem topEleven (start : Closed []) (h : Pack X I B) (hx : X.card=11)
    (hi : I.card=28) (bad : weight I B=117) :
    (I.filter fun i => (B i).card=5).card = 5 ∧ (I.filter fun i => (B i).card=4).card = 23 ∧
    ∀ i ∈ I, 4 ≤ (B i).card ∧ (B i).card ≤ 5 := by
  have sm (i) (mi : i ∈ I) : (B i).card ≤ 5 := by
    by_contra! u
    have g := wide h (by omega) (by omega) mi u (by omega)
    have v := (card_le_card (h.sub i mi)).trans hx.le
    rw [hi,hx,bad] at g
    generalize (B i).card=k at u v g
    interval_cases k <;> norm_num [Nat.choose] at g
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

  have d : Disjoint P Q := by
    apply disjoint_left.mpr
    intro i hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega
  have e' := card_le_card (show P ∪ Q ⊆ I from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint d] at e'
  change P.card=5 ∧ Q.card=23 ∧ _
  exact ⟨by omega,by omega,fun i mi => ⟨norm i mi,sm i mi⟩⟩
end Z

namespace F5
open R2 Z
def Small11 : Prop := ∀ (S : Finset V) (P Q : Family), System S P Q 11 → P.card=5 → Q.card=23 →
    (∀ x ∈ S, ∃ u ∈ Q, x ∈ u) → Catalog11 S (P ∪ Q)
theorem case11 (a : Small11) (C : AllTables) : Eleven := by
  intro A f _ i guard S sub size deg w
  have eq : S=row A i := eq_of_subset_of_card_le sub (by unfold d at deg;omega)
  subst S
  let I := univ.erase i
  let B j := row A i ∩ row A j
  have h : Pack (row A i) I B := packRow A f i
  have n : I.card=28 := by simp [I]
  have z : weight I B=117 := (occWeight _ _ _).symm.trans w
  obtain ⟨p,q,l⟩ := topEleven node0_0 h size n z
  obtain ⟨sys',inF,cp,cq⟩ := extracted h size
  have covered (x) (mx : x ∈ row A i) : ∃ u ∈ binsOf I B 4, x ∈ u := by
    have mk := ten (packDelete h x) (by rw [card_erase_of_mem mx,size]) (by omega)
      (fun j mj => (card_le_card (erase_subset _ _)).trans (l _ mj).2)
    have b := weightErase x I B
    have t : (I.filter fun j => x ∈ B j) = (row (tr A) x).erase i := by
      ext y
      simp only [I,B,mem_filter,mem_erase,mem_univ,true_and,mem_inter,mx]
      simp [row,tr]
    have e : load I B x+1=d (tr A) x := by
      rw [load,t]
      exact card_erase_add_one (show i ∈ row (tr A) x by simpa [row,tr] using mx)
    have r := guard x mx
    have g : 6 ≤ load I B x := by omega
    obtain ⟨j,mj,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show (I.filter (fun j => (B j).card=5)).card < (I.filter fun j => x ∈ B j).card by
        unfold load at g;omega)
    obtain ⟨v,m⟩ := mem_filter.mp mj
    have sz : (B j).card=4 := by
      have := l j v
      by_contra n4
      exact ne (mem_filter.mpr ⟨v,by omega⟩)
    exact ⟨B j,mem_image_of_mem _ (mem_filter.mpr ⟨v,sz⟩),m⟩
  have v := a _ _ _ sys' (cp.trans p) (cq.trans q) covered
  exact outside11 C f size (presentMono v inF)
#print axioms case11
end F5
