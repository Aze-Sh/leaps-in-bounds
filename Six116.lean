import Upper28
open Finset
open Z (Pack weight load)
open F5 (V Family Bucket Bins Present Listed)
open Fast (blocks)
open Pass28 (go stop)
namespace Shape29
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000
variable {X I : Finset V} {B : V → Finset V}

theorem ceiling (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) (i) (mi : i∈I) : (B i).card≤6 := by
  by_contra! gt
  have v := Z.wide h (by omega) (by omega) mi (by omega) (by omega)
  have a := (card_le_card (h.sub i mi)).trans hx.le
  rw [w,hx,hi] at v
  generalize (B i).card=k at gt a v
  interval_cases k <;> norm_num [Nat.choose] at v

theorem outside (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) {r : V} (mr : r∈I) (sr : (B r).card=6)
    (j) (mj : j∈I.erase r) : (B j \ B r).card≤4 := by
  by_contra! b
  let T := X \ B r
  let A := X \ B j
  let L := (I.erase r).erase j
  have vj := (mem_erase.mp mj).2
  have sub : L⊆I := (erase_subset _ _).trans (erase_subset _ _)
  have tc : T.card=5 := by rw [show T=X \ B r from rfl,card_sdiff_of_subset (h.sub r mr),hx,sr]
  have same : B j \ B r=T := eq_of_subset_of_card_le
    (sdiff_subset_sdiff (h.sub j vj) (Subset.refl _)) (by omega)
  have tsub : T⊆B j := same.symm.subset.trans sdiff_subset
  have ms (i) (mi : i∈L) : (B i ∩ B r).card≤2 :=
    h.meet _ (sub mi) _ mr (mem_erase.mp (mem_erase.mp mi).2).1
  have mt (i) (mi : i∈L) : (B i ∩ B j).card≤2 :=
    h.meet _ (sub mi) _ vj (mem_erase.mp mi).1
  have sep (i) (mi : i∈L) : (B i \ B r).card≤2 := by
    have s : B i \ B r⊆T := sdiff_subset_sdiff (h.sub i (sub mi)) (Subset.refl _)
    exact (card_le_card (subset_inter sdiff_subset (s.trans tsub))).trans (mt i mi)
  have cap (i) (mi : i∈L) : (B i).card≤4 := by
    have := ms i mi
    have := sep i mi
    have := card_sdiff_add_card_inter (B i) (B r)
    omega
  have lc : L.card=26 := by unfold L;rw [card_erase_of_mem mj,card_erase_of_mem mr,hi]
  have sm := sum_le_sum cap
  rw [sum_const,smul_eq_mul,lc] at sm
  have a := ceiling h hx hi w j vj
  unfold weight at w
  rw [← add_sum_erase _ _ mr,← add_sum_erase _ _ mj,sr] at w
  change 6+((B j).card+∑ i∈L,(B i).card)=116 at w
  have ac : A.card=5 := by unfold A;rw [card_sdiff_of_subset (h.sub _ vj),hx];omega
  have full := (sum_eq_sum_iff_of_le cap).mp
    (show (∑ i∈L,(B i).card)=∑ _∈L,(4:ℕ) by rw [sum_const,smul_eq_mul,lc];omega)
  have dis : Disjoint A T := disjoint_left.mpr fun _ m u => (mem_sdiff.mp m).2 (tsub u)
  have bound := Z.twoTwo (Z.restrictPack h sub) A T ac tc dis (by
    intro i mi
    have z := h.sub i (sub mi)
    have da : B i ∩ A=B i \ B j := by
      ext x
      simp only [A,mem_inter,mem_sdiff]
      exact ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,z u.1,u.2⟩⟩
    have dt : B i ∩ T=B i \ B r := by
      ext x
      simp only [T,mem_inter,mem_sdiff]
      exact ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,z u.1,u.2⟩⟩
    have sa : A⊆B r := by
      intro x m
      exact by_contra fun ne => (mem_sdiff.mp m).2 (tsub (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,ne⟩))
    have le := (card_le_card (inter_subset_inter (Subset.refl (B i)) sa)).trans (ms i mi)
    have := full i mi
    have := mt i mi
    have := ms i mi
    have := card_sdiff_add_card_inter (B i) (B j)
    have := card_sdiff_add_card_inter (B i) (B r)
    rw [da] at le
    rw [da,dt]
    omega)
  omega

/-- When a six-block is present the one-inside, two-outside
    triple budget is tight. There is a disjoint four-block, and the
    remaining blocks are four- and five-sets. -/
theorem sixShape (h : Pack X I B) (hx : X.card=11) (hi : I.card=28)
    (w : weight I B=116) {r : V} (mr : r∈I) (sr : (B r).card=6) :
    (∃ j∈I, (B j).card=4 ∧ (B j ∩ B r).card=0) ∧
      blocks (I.image B) 5=2 ∧ blocks (I.image B) 4=25 := by
  let J := I.erase r
  have jc : J.card=27 := by unfold J;rw [card_erase_of_mem mr,hi]
  have sub : J ⊆ I := erase_subset _ _
  have t : ∑ i∈J,(B i).card=110 := by
    unfold weight at w
    rw [← add_sum_erase _ _ mr,sr] at w
    unfold J;omega
  have a (i) (mi : i ∈ J) : (B i ∩ B r).card ≤ 2 :=
    h.meet _ (sub mi) _ mr (mem_erase.mp mi).1
  have b (i) (mi : i∈J) := outside h hx hi w mr sr i mi
  have q := Z.tripleBudget (Z.restrictPack h sub) (B r) 1 2 rfl
  simp only [Nat.choose_one_right,sr,card_sdiff_of_subset (h.sub r mr),hx] at q
  change (∑ i∈J,(B i ∩ B r).card*((B i \ B r).card.choose 2))≤60 at q
  let T := X \ B r
  have tc : T.card=5 := by unfold T;rw [card_sdiff_of_subset (h.sub _ mr),hx,sr]
  have one : (J.filter (fun i => (B i \ B r).card=4)).card≤1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i \ B r) ∪ (B j \ B r) ⊆ T from union_subset
      (sdiff_subset_sdiff (h.sub _ (sub vi)) (Subset.refl _))
      (sdiff_subset_sdiff (h.sub _ (sub vj)) (Subset.refl _)))
    have l := (card_le_card (show (B i \ B r) ∩ (B j \ B r) ⊆ B i ∩ B j from
      inter_subset_inter sdiff_subset sdiff_subset)).trans (h.meet i (sub vi) j (sub vj) ne)
    have v := card_union_add_card_inter (B i \ B r) (B j \ B r)
    omega
  let g (i) := 14+(B i ∩ B r).card*(B i \ B r).card.choose 2+
      2*(if (B i \ B r).card=4 then 1 else 0)
  have line (i) (mi : i∈J) : 4*(B i).card≤g i := by
    have v := a _ mi
    have u := b _ mi
    unfold g
    rw [← card_sdiff_add_card_inter (B i) (B r)]
    generalize (B i ∩ B r).card=m at v ⊢
    generalize (B i \ B r).card=n at u ⊢
    interval_cases m <;> interval_cases n <;> decide
  have y := sum_le_sum line
  unfold g at y
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,jc,← card_filter,t] at y
  have tight (i) (mi : i∈J) : 4*(B i).card=g i := by
    apply (sum_eq_sum_iff_of_le line).mp _ i mi
    unfold g
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,jc,← card_filter,t]
    omega
  have only (i) (mi : i∈J) :
      ((B i).card=4 ∨ (B i).card=5) ∧
        ((B i \ B r).card=4 → (B i).card=4 ∧ (B i ∩ B r).card=0) := by
    have e := tight i mi
    unfold g at e
    have f := card_sdiff_add_card_inter (B i) (B r)
    have v := a _ mi
    have u := b _ mi
    generalize (B i ∩ B r).card=m at v f e ⊢
    generalize (B i \ B r).card=n at u f e ⊢
    rw [← f] at e ⊢
    interval_cases m <;> interval_cases n <;> first | decide | norm_num [Nat.choose] at e
  obtain ⟨j,mj⟩ := card_pos.mp
    (show 0<(J.filter fun i => (B i \ B r).card=4).card by omega)
  obtain ⟨uj,zj⟩ := mem_filter.mp mj
  refine ⟨⟨j,sub uj,(only _ uj).2 zj⟩,?_⟩
  have s := sum_congr (s₁:=J) rfl (fun i mi => show (B i).card=
      4+(if (B i).card=5 then 1 else 0) by have := (only i mi).1;split <;> omega)
  have e := sum_congr (s₁:=J) rfl (fun i mi => show (B i).card+
      (if (B i).card=4 then 1 else 0)=5 by have := (only i mi).1;split <;> omega)
  rw [t,sum_add_distrib,sum_const,smul_eq_mul,jc,← card_filter] at s
  rw [sum_add_distrib,t,sum_const,smul_eq_mul,jc,← card_filter] at e
  have f (k : ℕ) (ne : k≠6) : (I.filter fun i => (B i).card=k)=(J.filter fun i => (B i).card=k) := by
    ext i
    simp only [J,mem_filter,mem_erase]
    constructor
    · rintro ⟨m,u⟩
      exact ⟨⟨by rintro rfl;omega,m⟩,u⟩
    exact fun v => ⟨v.1.2,v.2⟩
  rw [Sharp.frequency h (by decide),Sharp.frequency h (by decide), Sharp.freq,Sharp.freq,
      f 5 (by decide),f 4 (by decide)]
  omega

#print axioms ceiling
#print axioms outside
#print axioms sixShape
end Shape29
