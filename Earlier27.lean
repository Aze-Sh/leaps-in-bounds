import Independent
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem elSmall (start : Closed []) (h : Pack X I B) (hx : X.card=11)
    (hi : 25 ≤ I.card) (hu : I.card ≤ 26) (sm : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ I.card*3+32 := by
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
  apply start (P.image H) (Q.image H) _ id Function.injective_id (by simp)
  refine ⟨ap,aq,?_,sp,sq,by omega,by omega⟩
  intro u mu v mv
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
  obtain ⟨li,ci⟩ := mem_filter.mp mi
  obtain ⟨lj,cj⟩ := mem_filter.mp mj
  exact meet i li j lj (by rintro rfl; omega)
theorem ten25 (h : Pack X I B) (hx : X.card=10) (hi : I.card=25)
    (small : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ 101 := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    rw [show 101 = I.card*4+1 by omega]
    apply Nat.le_succ_of_le
    exact sum_le_card_nsmul I _ 4 fun i hi => by simpa using (show (B i).card ≤ 4 by have := small i hi; have := has i hi; omega)
  obtain ⟨r,hr,sr⟩ := has
  let J := I.erase r
  let S := B r
  let T := X \ S
  have ht : T.card=5 := by unfold T S; rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have de (i) (mi : i ∈ I) : (B i \ S) = B i ∩ T := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i mi e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
  have split (i) (mi : i ∈ I) : (B i).card = b i + a i := by
    have := card_sdiff_add_card_inter (B i) S
    rw [de i mi] at this
    exact this.symm
  have lim (i) (mi : i ∈ J) : a i ≤ 2 := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
  have main := add_sum_erase I (fun i => (B i).card) hr
  change (B r).card + weight J B = weight I B at main
  have jc : J.card = I.card-1 := card_erase_of_mem hr
  by_cases top : ∃ j ∈ J, b j = 5
  · obtain ⟨j,hj,e⟩ := top
    have sub : T ⊆ B j := by
      have v : B j ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by change T.card ≤ b j; omega)
      exact inter_eq_right.mp v
    have two (i) (m : i ∈ J.erase j) : b i ≤ 2 :=
      (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
        (h.meet i (mem_erase.mp (mem_erase.mp m).2).2 j (mem_erase.mp hj).2 (mem_erase.mp m).1)
    have bound := twoTwo (restrictPack h (show (J.erase j).filter (fun i => (B i).card = 4) ⊆ I from
      (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))) S T sr ht dt
      (by
        intro i mi
        obtain ⟨m,c⟩ := mem_filter.mp mi
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        change a i = 2 ∧ 2 ≤ b i
        omega)
    have q := sum_le_sum (s:=J.erase j) (f:=fun i => (B i).card)
      (g:=fun i => 3 + if (B i).card=4 then 1 else 0) (by
        intro i m
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hj,← card_filter] at q
    have w := add_sum_erase J (fun i => (B i).card) hj
    have := small j (mem_erase.mp hj).2
    unfold weight at *
    omega
  push Not at top
  have z := twoTwo (restrictPack h ((filter_subset (fun i => a i = 2 ∧ b i ≥ 2) J).trans
    (erase_subset _ _))) S T sr ht dt (fun i mi => (mem_filter.mp mi).2)
  have x : (J.filter (fun i => b i=4)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i ∩ T) ∪ (B j ∩ T) ⊆ T from union_subset inter_subset_right inter_subset_right)
    have l := (card_le_card (show (B i ∩ T) ∩ (B j ∩ T) ⊆ B i ∩ B j from
      inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.meet i (mem_erase.mp vi).2 j (mem_erase.mp vj).2 ne)
    have w := card_union_add_card_inter (B i ∩ T) (B j ∩ T)
    unfold b at *
    omega
  have bud := tripleBudget (restrictPack h (show J ⊆ I from erase_subset _ _)) S 1 2 rfl
  simp only [Nat.choose_one_right,show S.card=5 from sr,show (X \ S).card = 5 from ht] at bud
  have q := sum_le_sum (s:=J) (f:=fun i => 3*(B i).card)
    (g:=fun i => 9 + a i*(B i \ S).card.choose 2 +
      (if a i=2 ∧ b i ≥ 2 then 1 else 0) + 3*(if b i=4 then 1 else 0)) (by
       intro i m
       have mi := (mem_erase.mp m).2
       have la := lim i m
       have lb := top i m
       have ls := small i mi
       rw [split i mi] at ls ⊢
       rw [de i mi]
       change _ ≤ 9 + a i*(b i).choose 2 + _ + _
       have v : b i ≤ 4 := by omega
       generalize a i = l at la ls ⊢
       generalize b i = o at v ls ⊢
       interval_cases l <;> interval_cases o <;> first | decide | omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul, ← card_filter] at q
  change ∑ i ∈ J, a i*(B i \ S).card.choose 2 ≤ 50 at bud
  unfold weight at *
  omega
set_option maxHeartbeats 3000000
def lim (n k : ℕ) : ℕ :=
  if k ≤ 9 then (k.choose 3+8*(n-1))/3
  else if k=10 then (if n=26 then 101 else 104)
  else if k=11 then (if n=26 then 107 else 110)
  else if k=12 then (if n=26 then 113 else 117)
  else (if n=26 then 123 else 127) + (k-13)*9

theorem early (start : Closed []) (n : ℕ) (hn : n=26 ∨ n=27)
    (h : Pack X I B) (c : I.card=n-1) : weight I B ≤ lim n X.card := by
  by_cases sm : X.card ≤ 9
  · have z := smallK h sm
    rw [lim,if_pos sm]
    omega
  have mid (Y : Finset α) (D : ι → Finset α) (p : Pack Y I D)
      (l : 10 ≤ Y.card) (r : Y.card ≤ 13) : weight I D ≤ lim n Y.card := by
    by_cases b : ∃ j ∈ I, 6 ≤ (D j).card
    · obtain ⟨j,mj,cj⟩ := b
      have u := wide p r (by omega) mj cj (by omega)
      have v := (card_le_card (p.sub j mj)).trans r
      generalize Y.card = k at u l r ⊢
      generalize (D j).card = m at u cj v
      rw [c] at u
      rcases hn with rfl|rfl <;> interval_cases k <;> interval_cases m <;>
        norm_num [lim,Nat.choose] at u ⊢ <;> omega
    push Not at b
    have ss (i) (mi : i ∈ I) : (D i).card ≤ 5 := Nat.le_of_lt_succ (b i mi)
    have dd : Y.card=10 ∨ Y.card=11 ∨ Y.card=12 ∨ Y.card=13 := by omega
    rcases dd with e|e|e|e
    · rw [e]
      rcases hn with rfl|rfl
      · exact ten25 p e c ss
      · exact (ten p e c.ge ss).trans (by rw [c]; decide)
    · have k := elSmall start p e (by omega) (by omega) ss
      rw [e]
      rcases hn with rfl|rfl <;> norm_num [lim] at * <;> omega
    · have k := (small5 p e.le ss).1
      rw [e]
      rcases hn with rfl|rfl <;> norm_num [lim] at * <;> omega
    · obtain ⟨x,mx,lo⟩ := exists_min_image Y (load I D) (card_pos.mp (by omega))
      have lower := sum_le_sum lo
      rw [sum_const,smul_eq_mul,loadTotal p.sub,e] at lower
      have bd := (small5 (packDelete p x) (by rw [card_erase_of_mem mx,e])
        (fun i mi => (card_le_card (erase_subset _ _)).trans (ss i mi))).1
      rw [card_erase_of_mem mx,e] at bd
      have w := weightErase x I D
      rw [e]
      rcases hn with rfl|rfl <;> norm_num [lim] at * <;> omega
  by_cases big : 13 ≤ X.card
  · have u := grow h big (u:=lim n 13) (by
      intro s D p m; rw [← m]; exact mid s D p (by omega) m.le)
    rcases hn with rfl|rfl <;>
      simp [lim,sm,show X.card≠10 by omega,show X.card≠11 by omega,show X.card≠12 by omega] at u ⊢
    all_goals omega
  exact mid X B h (by omega) (by omega)

end Z
