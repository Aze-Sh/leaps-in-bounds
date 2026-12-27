import Fano2
open Finset
namespace Sharp
open Z (Pack weight load)
set_option maxHeartbeats 4000000
variable {X I S T J : Finset V} {B : V → Finset V}
theorem sumAcross (S J : Finset V) (B : V → Finset V) (g : V → ℕ) :
    ∑ x ∈ S, ∑ i ∈ J with x ∈ B i, g i = ∑ i ∈ J, (B i ∩ S).card*g i := by
  simp only [sum_filter,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,show S.filter (· ∈ B i) = B i ∩ S by rw [filter_mem_eq_inter,inter_comm]]
  rw [sum_const,smul_eq_mul]

theorem innerNine (h : Pack X I B) (hx : X.card=13) (hi : I.card=28)
    (w : 131 ≤ weight I B) (l : ∀ x ∈ X, 9 ≤ load I B x)
    {r} (mr : r ∈ I) (sr : (B r).card=6) :
    2 ≤ ((B r).filter fun x => load I B x=9).card := by
  by_contra! few
  let J := I.erase r
  let S := B r
  let T := X \ S
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have sc : S.card=6 := sr
  have tc : T.card=7 := by unfold T;rw [card_sdiff_of_subset (h.sub _ mr),hx,sr]
  have jc : J.card=27 := by unfold J;rw [card_erase_of_mem mr,hi]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  have js : J ⊆ I := erase_subset _ _
  have hj := Z.restrictPack h js
  have de (i) (mi : i ∈ J) : (B i).card=a i+b i := by
    have e : B i ∩ T = B i \ S := by
      ext y; simp only [T,mem_sdiff,mem_inter]
      exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,h.sub _ (js mi) m.1,m.2⟩⟩
    unfold a b
    rw [e,Nat.add_comm,card_sdiff_add_card_inter]
  have big (i) (mi : i ∈ I) : (B i).card≤6 := by
    have c := sum_le_sum (s:=B i) (fun x mx => l x (h.sub _ mi mx))
    rw [sum_const,smul_eq_mul,Z.sumLoads,← add_sum_erase _ _ mi,inter_self] at c
    have v := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
      (fun j mj => h.meet _ mi _ (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem mi,hi] at v
    omega
  have bound (i) (mi : i ∈ J) : a i ≤ 2 := h.meet _ (js mi) _ mr (mem_erase.mp mi).1
  have vx (x) (mx : x ∈ S) : load I B x = load J B x + 1 := by
    unfold load J
    rw [filter_erase,card_erase_add_one (mem_filter.mpr ⟨mr,mx⟩)]
  have lo (x) (mx : x ∈ S) : 9 ≤ load J B x + if load I B x=9 then 1 else 0 := by
    have := vx x mx; have := l x (h.sub r mr mx);split <;> omega
  have mins := sum_le_sum lo
  rw [sum_const,smul_eq_mul,sc,sum_add_distrib,← card_filter,Z.sumLoads] at mins
  simp_rw [inter_comm S] at mins
  change 6*9 ≤ (∑ i ∈ J, a i)+(S.filter fun x => load I B x=9).card at mins
  change (S.filter fun x => load I B x=9).card<2 at few
  have tot : 53 ≤ ∑ i ∈ J, a i := by omega
  have au := sum_le_card_nsmul J a 2 bound
  rw [jc,smul_eq_mul] at au
  have pos (i) (mi : i ∈ J) : 1 ≤ a i := by
    have g := sum_le_card_nsmul (J.erase i) (fun i => a i) 2 (fun _ m => bound _ (mem_erase.mp m).2)
    rw [smul_eq_mul,card_erase_of_mem mi,jc] at g
    rw [← add_sum_erase _ _ mi] at tot
    omega
  have single : (∑ i ∈ J, a i) + (J.filter (fun i => a i=1)).card=54 := by
    have q := sum_congr (s₁:=J) rfl (f:=fun i => a i+if a i=1 then 1 else 0)
      (g:=fun _ => 2) (by intro i mi;have := bound i mi; have := pos i mi;split <;> omega)
    rw [sum_const,smul_eq_mul,jc,sum_add_distrib,← card_filter] at q
    exact q
  have val (x) (mx : x ∈ S) :
      ∑ i ∈ J with x ∈ B i, b i ≤ 5+2*load J B x+(if load I B x=9 then 1 else 0)+
        (∑ i ∈ J with x ∈ B i, if a i=1 then 1 else 0) := by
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
    have lower := l x (h.sub _ mr mx)
    change ∑ i ∈ K, b i ≤ 5+2*K.card+(if load I B x=9 then 1 else 0)+
      (∑ i ∈ K, if a i=1 then 1 else 0)
    by_cases eq : K.card=9
    · by_cases one : ∃ i ∈ K, a i=1
      · have ne : 1 ≤ (K.filter fun i => a i=1).card := card_pos.mpr (by
          obtain ⟨i,mi,u⟩ := one;exact ⟨i,mem_filter.mpr ⟨mi,u⟩⟩)
        rw [← card_filter]
        omega
      push Not at one
      have s := shortOnTen hj sc tc dt mx ks eq hit
        (fun i mi => show a i=2 by have := one _ mi;have := bound _ (ks mi);have := pos _ (ks mi);omega)
      change (∑ i ∈ K, b i) ≤ 23 at s
      omega
    split <;> omega
  have flow := sum_le_sum val
  rw [sumAcross,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sc,
    ← mul_sum,Z.sumLoads,← card_filter,sumAcross] at flow
  simp_rw [inter_comm S] at flow
  have oneSum : (∑ i ∈ J, a i*(if a i=1 then 1 else 0))=(J.filter fun i => a i=1).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp_all only [mul_one,mul_zero]
  change ∑ i ∈ J, a i*b i ≤ 6*5 + 2*(∑ i ∈ J, a i) + (S.filter fun x => load I B x=9).card +
    ∑ i ∈ J, a i*(if a i=1 then 1 else 0) at flow
  rw [oneSum] at flow
  have low := sum_le_sum (s:=J) (f:=fun i => 2*(B i).card)
    (g:=fun i => a i*b i+2*a i+5*(if a i=1 then 1 else 0)) (by
      intro i mi
      have d := de i mi
      have := big i (js mi)
      have x := pos i mi
      have y := bound i mi
      rcases (show a i=1 ∨ a i=2 by omega) with e|e <;> rw [e] <;> norm_num <;> omega)
  simp only [sum_add_distrib,← mul_sum,← card_filter] at low
  have e : weight I B=6+∑ i ∈ J,(B i).card := by
    unfold weight J
    rw [← add_sum_erase _ _ mr,sr]
  omega
#print axioms innerNine
end Sharp
