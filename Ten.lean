import Budget
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem pairPack (h : Pack X I B) {x : α} (all : ∀ i ∈ I, x ∈ B i) (s : Finset α) (hx : x ∉ s) :
    ∑ i ∈ I, (B i ∩ s).card.choose 2 ≤ s.card.choose 2 := by
  let U (i : ι) := powersetCard 2 (B i ∩ s)
  have dis : (I : Set ι).PairwiseDisjoint U := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨su,cu⟩ := mem_powersetCard.mp hu
    have t := (mem_powersetCard.mp hv).1
    have sub : insert x u ⊆ B i ∩ B j :=
      insert_subset (mem_inter.mpr ⟨all i hi, all j hj⟩)
        (subset_inter (su.trans inter_subset_left) (t.trans inter_subset_left))
    have := (card_le_card sub).trans (h.meet i hi j hj ne)
    rw [card_insert_of_notMem (fun he => hx (mem_inter.mp (su he)).2),cu] at this
    omega
  have sub : I.biUnion U ⊆ powersetCard 2 s := by
    intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hi).1.trans inter_subset_right,(mem_powersetCard.mp hi).2⟩
  simpa only [card_biUnion dis,U,card_powersetCard] using card_le_card sub

theorem twoTwo (h : Pack X I B) (S : Finset α) (T : Finset α)
    (hs : S.card=5) (ht : T.card=5) (hd : Disjoint S T)
    (sizes : ∀ i ∈ I, (B i ∩ S).card=2 ∧ 2 ≤ (B i ∩ T).card) : I.card ≤ 20 := by
  let f i := B i ∩ S
  have eq := sum_fiberwise_of_maps_to (t:=S.powersetCard 2) (s:=I) (g:=f)
    (fun i hi => mem_powersetCard.mpr ⟨inter_subset_right,(sizes i hi).1⟩) (fun _ => (1:ℕ))
  have a := sum_le_card_nsmul (S.powersetCard 2) (fun p => ∑ i ∈ I with f i = p, (1:ℕ)) 2 (by
    intro p hp
    let J := I.filter (fun i => f i = p)
    have pc := (mem_powersetCard.mp hp).2
    have dis : (J : Set ι).PairwiseDisjoint (fun i => B i ∩ T) := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro x xi xj
      have mi := mem_filter.mp (show i ∈ J from hi)
      have mj := mem_filter.mp (show j ∈ J from hj)
      have sp : p ⊆ B i ∩ B j := subset_inter (by rw [← mi.2]; exact inter_subset_left)
        (by rw [← mj.2]; exact inter_subset_left)
      have xp : x ∉ p := fun z => disjoint_left.mp hd ((mem_powersetCard.mp hp).1 z) (mem_inter.mp xi).2
      have bd := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp xi).1,(mem_inter.mp xj).1⟩) sp)).trans
        (h.meet i mi.1 j mj.1 ne)
      rw [card_insert_of_notMem xp,pc] at bd
      omega
    have b := card_le_card (show J.biUnion (fun i => B i ∩ T) ⊆ T from
       biUnion_subset.mpr (fun _ _ => inter_subset_right))
    rw [card_biUnion dis,ht] at b
    have c := (sum_le_sum (s:=J) (fun i hi => (sizes i (mem_filter.mp hi).1).2)).trans b
    simp only [sum_const,smul_eq_mul] at c ⊢
    change J.card*1 ≤ 2
    omega)
  rw [eq] at a
  simp [hs,card_powersetCard] at a
  exact a

theorem ten (h : Pack X I B) (hx : X.card=10) (hi : 26 ≤ I.card)
    (small : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ 4*I.card := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    rw [Nat.mul_comm]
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
end Z
