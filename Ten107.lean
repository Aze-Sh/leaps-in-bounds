import EightAny
import Lower28
import Lines310
open Finset
namespace Sharp
/- The local congruence argument of TenEven at the threshold 3N+26. -/
open Z (Pack weight restrictPack twoTwo)
set_option maxHeartbeats 2200000
variable {X I : Finset V} {B : V → Finset V}
theorem tenThreshold310 (h : Pack X I B) (hx : X.card=10) (hi : 26≤I.card)
    (w : 3*I.card+26 ≤ weight I B) : ∀ i ∈ I, (B i).card ≤ 4 := by
  have small (i) (mi : i ∈ I) : (B i).card ≤ 5 := by
    by_contra! large
    have v := card_le_card (h.sub i mi)
    have t := Z.lin (restrictPack h (erase_subset i I)) (h.sub i mi) 4 12 2 1 (fun _ => 0) (by
      intro j mj
      have m := (mem_erase.mp mj).2
      have d := h.meet j m i mi (mem_erase.mp mj).1
      have f := card_le_card (sdiff_subset_sdiff (h.sub _ m) (Subset.refl (B i)))
      rw [card_sdiff_of_subset (h.sub i mi),hx] at f
      have u : (B j \ B i).card≤4 := by omega
      rw [← card_sdiff_add_card_inter (B j) (B i)]
      generalize (B j ∩ B i).card = a at d ⊢
      generalize (B j \ B i).card = b at u ⊢
      interval_cases a <;> interval_cases b <;> decide)
    rw [card_erase_of_mem mi,hx,sum_const_zero] at t
    have e : weight I B=(B i).card + weight (I.erase i) B := (add_sum_erase I _ mi).symm
    rw [hx] at v
    generalize (B i).card=m at e large v t
    interval_cases m <;> norm_num [Nat.choose] at t <;> omega
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    intro i mi
    have := has i mi
    have := small i mi
    omega
  exfalso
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
  have hj := restrictPack h (show J ⊆ I from erase_subset _ _)
  have out (i) (m : i ∈ J) : b i ≤ 4 := by
    have v : b i ≤ 5 := (card_le_card (inter_subset_right (s₁:=B i))).trans ht.le
    have := top _ m
    omega
  let z (i) := if a i=2 ∧ b i=2 then 1 else 0
  let e (i) := if a i=1 ∧ b i=2 then 1 else 0
  let A (i) := (b i).choose 2
  have q := sum_le_sum (s:=J) (f:=fun i => 3*(B i).card+e i)
    (g:=fun i => 9 + a i*A i+z i+3*(if b i=4 then 1 else 0)) (by
       intro i m
       have mi := (mem_erase.mp m).2
       have la := lim i m
       have lb := out i m
       rw [split i mi]
       unfold e A z
       generalize a i=l at la ⊢
       generalize b i=k at lb ⊢
       interval_cases l <;> interval_cases k <;> decide)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul, ← card_filter] at q
  have cross (y) (my : y ∈ S) :
      (∑ i ∈ J with y ∈ B i, A i) + (∑ i ∈ J with y ∈ B i, z i) ≤
      17 + (∑ i ∈ J with y ∈ B i, e i) := by
    let K := J.filter (y ∈ B ·)
    exact localMod (restrictPack hj (show K ⊆ J from filter_subset _ _))
      sr ht dt my (fun _ m => (mem_filter.mp m).2) (fun _ m => lim _ (mem_filter.mp m).1)
      (fun _ m => out _ (mem_filter.mp m).1)
  have cx := sum_le_sum cross
  rw [sum_add_distrib,sum_add_distrib,sumAcross,sumAcross,sumAcross,sum_const,smul_eq_mul,
    show S.card=5 from sr] at cx
  have ac := sum_le_sum (s:=S) (f:=fun y => ∑ i ∈ J with y ∈ B i, A i)
    (g:=fun _ => 10) (by
      intro y my
      let K := J.filter (y ∈ B ·)
      have p := Z.pairPack (restrictPack hj (show K ⊆ J from filter_subset _ _))
        (x:=y) (fun _ m => (mem_filter.mp m).2) T (disjoint_left.mp dt my)
      rw [ht] at p
      exact p)
  rw [sumAcross,sum_const,smul_eq_mul,show S.card=5 from sr] at ac
  have pz : ∑ i ∈ J, a i*z i = 2*∑ i ∈ J,z i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold z
    split <;> omega
  have pe : ∑ i ∈ J, a i*e i = ∑ i ∈ J,e i := by
    apply sum_congr rfl
    intro i _
    unfold e
    split <;> omega
  change (∑ i ∈ J, a i*A i)+(∑ i ∈ J, a i*z i) ≤ 5*17+(∑ i ∈ J,a i*e i) at cx
  change ∑ i ∈ J, a i*A i ≤ 5*10 at ac
  rw [pz,pe] at cx
  unfold weight at *
  omega
#print axioms tenThreshold310
end Sharp


open Finset Z R2
namespace D310
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {A : M} {i j : P}

theorem lowBlock (f : Free A) (k : d A i=10) (v : cost A i=107)
    (j : P) (ne : j≠i) : (row A i ∩ row A j).card≤4 := by
  obtain ⟨X,I,B,h,sz,hi,t,_,im,_⟩ := G28.tag A f i
  have sm := Sharp.tenThreshold310 h (sz.trans k) (by omega) (by omega)
  have r : (row A i ∩ row A j).image Fin.castSucc∈I.image B := by
    rw [im]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩)
  obtain ⟨u,mu,eq⟩ := mem_image.mp r
  have a := sm _ mu
  rw [eq,card_image_of_injective _ (Fin.castSucc_injective _)] at a
  exact a
#print axioms lowBlock
end D310
