import SixUpper
open Finset Z
namespace Best
open Sharp (sumAcross shortOnTen)
variable {X I : Finset F5.V} {B : F5.V → Finset F5.V}
set_option maxHeartbeats 2600000
theorem noHotSix (h : Pack X I B) (hx : X.card=13) (hi : I.card=29)
    (w : weight I B=135) (up : ∀ x ∈ X, load I B x ≤ 12)
    {r} (mr : r ∈ I) (sr : (B r).card=6)
    (l : ∀ x ∈ B r, 10 ≤ load I B x) : False := by
  let J := I.erase r
  let S := B r
  let T := X \ S
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have sc : S.card=6 := sr
  have tc : T.card=7 := by unfold T;rw [card_sdiff_of_subset (h.sub _ mr),hx,sr]
  have jc : J.card=28 := by unfold J;rw [card_erase_of_mem mr,hi]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  have js : J ⊆ I := erase_subset _ _
  have hj := Z.restrictPack h js
  have de (i) (mi : i ∈ J) : (B i).card=a i+b i := by
    have e : B i ∩ T = B i \ S := by
      ext y; simp only [T,mem_sdiff,mem_inter]
      exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,h.sub _ (js mi) m.1,m.2⟩⟩
    unfold a b
    rw [e,Nat.add_comm,card_sdiff_add_card_inter]

  have big := sixUpper h hx hi w
  have bound (i) (mi : i ∈ J) : a i ≤ 2 := h.meet _ (js mi) _ mr (mem_erase.mp mi).1
  have vx (x) (mx : x ∈ S) : load I B x = load J B x + 1 := by
    unfold load J
    rw [filter_erase,card_erase_add_one (mem_filter.mpr ⟨mr,mx⟩)]

  have lo (x) (mx : x ∈ S) : 9 ≤ load J B x := by
    have := vx x mx
    have := l x mx
    omega
  have mins := sum_le_sum lo
  rw [sum_const,smul_eq_mul,sc,Z.sumLoads] at mins
  simp_rw [inter_comm S] at mins
  change 6*9 ≤ (∑ i ∈ J, a i) at mins
  have single : (∑ i ∈ J, a i) + (J.filter (fun i => a i=1)).card+
      2*(J.filter (fun i => a i=0)).card=56 := by
    have q := sum_congr (s₁:=J) rfl
      (f:=fun i => a i+(if a i=1 then 1 else 0)+2*(if a i=0 then 1 else 0))
      (g:=fun _ => 2) (by intro i mi;have := bound i mi;split_ifs <;> omega)
    rw [sum_const,smul_eq_mul,jc,sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← card_filter] at q
    exact q
  have val (x) (mx : x ∈ S) :
      ∑ i ∈ J with x ∈ B i, b i ≤ 5+2*load J B x+
        (∑ i ∈ J with x ∈ B i, if a i=1 ∧ b i≤4 then 1 else 0) := by
    let K := J.filter (x ∈ B ·)
    have ks : K ⊆ J := filter_subset _ _
    have hit (i) (mi : i ∈ K) := (mem_filter.mp mi).2
    have p := Z.pairPack (Z.restrictPack h (ks.trans js)) hit T (disjoint_left.mp dt mx)
    rw [tc] at p
    change ∑ i ∈ K, (b i).choose 2 ≤ 21 at p
    have q := sum_le_sum (s:=K) (f:=fun i => 2*b i) (g:=fun i => (b i).choose 2+3) (by
      intro i mi
      have r : b i≤7 := (card_le_card (show B i ∩ T ⊆ T from inter_subset_right)).trans tc.le
      generalize b i=k at r ⊢
      interval_cases k <;> first | decide | omega)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at q
    have e : load I B x=K.card+1 := vx x mx
    have lower := l x mx
    change ∑ i ∈ K, b i ≤ 5+2*K.card+
      (∑ i ∈ K, if a i=1 ∧ b i≤4 then 1 else 0)
    by_cases eq : K.card=9
    · by_cases one : ∃ i ∈ K, a i=1 ∧ b i≤4
      · have ne : 1 ≤ (K.filter fun i => a i=1 ∧ b i≤4).card := card_pos.mpr (by
          obtain ⟨i,mi,u⟩ := one;exact ⟨i,mem_filter.mpr ⟨mi,u⟩⟩)
        rw [← card_filter]
        omega
      push Not at one
      have pos (i) (mi : i ∈ K) : 1 ≤ a i :=
        card_pos.mpr ⟨x,mem_inter.mpr ⟨hit _ mi,mx⟩⟩
      by_cases tall : ∃ i ∈ K, 5≤b i
      · obtain ⟨v,mv,gt⟩ := tall
        have tt := sum_le_sum (s:=K) (f:=fun i => 2*b i+(if i=v then 1 else 0))
          (g:=fun i => (b i).choose 2+3) (by
            intro i mi
            have r := (show b i ≤ 7 from (card_le_card inter_subset_right).trans tc.le)
            split
            · next same =>
                subst i
                generalize b v=k at gt r ⊢
                interval_cases k <;> decide
            generalize b i=k at r ⊢
            interval_cases k <;> decide)
        rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos mv,sum_add_distrib,sum_const,smul_eq_mul] at tt
        omega
      push Not at tall
      have s := shortOnTen hj sc tc dt mx ks eq hit
        (fun i mi => show a i=2 by have := one _ mi;have := tall _ mi;have := bound _ (ks mi);have := pos _ mi;omega)
      change (∑ i ∈ K, b i) ≤ 23 at s
      omega
    omega

  have flow := sum_le_sum val
  rw [sumAcross,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sc,
    ← mul_sum,Z.sumLoads,sumAcross] at flow
  simp_rw [inter_comm S] at flow
  have oneSum : (∑ i ∈ J, a i*(if a i=1 ∧ b i≤4 then 1 else 0))=(J.filter fun i => a i=1 ∧ b i≤4).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp only [mul_one,mul_zero] <;> omega
  change ∑ i ∈ J, a i*b i ≤ 6*5 + 2*(∑ i ∈ J, a i) + ∑ i ∈ J, a i*(if a i=1 ∧ b i≤4 then 1 else 0) at flow
  rw [oneSum] at flow

  have low := sum_le_sum (s:=J) (f:=fun i => 2*(B i).card + if a i=1 ∧ b i≤4 then 1 else 0)
    (g:=fun i => a i*b i+2*a i+5*(if a i=1 then 1 else 0)+10*(if a i=0 then 1 else 0)) (by
      intro i mi
      have d := de i mi
      have size := big i (js mi)
      have y := bound i mi
      have non : (B i).card=6 → 1≤a i :=
        fun c => meetSix h hx hi w up mr sr (js mi) c (mem_erase.mp mi).1.symm
      rcases (show a i=0 ∨ a i=1 ∨ a i=2 by omega) with e|e|e <;> rw [e] <;>
        norm_num <;> first | omega | split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,← card_filter] at low
  have e : weight I B=6+∑ i ∈ J,(B i).card := by
    unfold weight J
    rw [← add_sum_erase _ _ mr,sr]
  omega
#print axioms noHotSix
end Best
