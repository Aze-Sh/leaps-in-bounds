import ShapeSeed
import Transfer27
open Finset Z R2
namespace G27
open F5 (Listed Present)
set_option maxHeartbeats 3800000
variable {X I : Finset V} {B : V → Finset V}
theorem specialLabel (h : Pack X I B) (k : X.card=11) {r u} (mr : r ∈ I) (mu : u ∈ I)
    (sr : (B r).card=6) (su : (B u).card=4) (ds : (B u ∩ B r).card=0) :
    Listed 11 X (I.image B) seed := by
  obtain ⟨f,hf⟩ := F5.startLabels k
  obtain ⟨x,mx,e⟩ := F5.mkLabel hf k (h.sub _ mr) sr
  obtain ⟨l,t⟩ := F5.nextOk initial x mx
  have p : F5.already f {B r} [x] := by simp [F5.already,e]
  obtain ⟨s,m,g,hg,v⟩ := F5.moveOk hf p t
  simp only [List.mem_singleton] at m
  subst s
  have eq : F5.rel g 2016=B r := mem_singleton.mp (v _ (by simp))
  obtain ⟨z,mz,hz⟩ := F5.mkLabel hg k (h.sub _ mu) su
  have pop : F5.pop (z &&& 2016) 11=0 := by
    have e : F5.decode 11 z ∩ F5.decode 11 2016=F5.decode 11 (z &&& 2016) := by
      ext i;simp [F5.decode,Nat.testBit_and]
    rw [← F5.decSize,← e,← card_image_of_injective _ hg.1,image_inter _ _ hg.1]
    change (F5.rel g z ∩ F5.rel g 2016).card=0
    rw [hz,eq,ds]
  obtain ⟨a,c⟩ := F5.nextOk nextPure z (List.mem_filter.mpr ⟨mz,beq_iff_eq.mpr pop⟩)
  apply F5.moveOk hg (s:=[z,2016]) _ c
  intro y my
  simp only [List.mem_cons,List.not_mem_nil,or_false] at my
  rcases my with rfl|rfl
  · rw [hz];exact mem_image_of_mem _ mu
  · rw [eq];exact mem_image_of_mem _ mr

theorem six11 (h : Pack X I B) (k : X.card=11) (c : I.card=26)
    (w : 109 ≤ weight I B) (r) (mr : r ∈ I) (bad : 6 ≤ (B r).card) :
    weight I B=109 ∧ Listed 11 X (I.image B) seed ∧
    (I.filter (fun i => (B i).card=4)).card=22 ∧ (I.filter (fun i => (B i).card=5)).card=3 := by
  have big (i) (mi : i ∈ I) : (B i).card ≤ 6 := by
    by_contra! gt
    have t := wide h (by omega) (by omega) mi (by omega) (by omega)
    have v := (card_le_card (h.sub _ mi)).trans k.le
    rw [k,c] at t
    generalize (B i).card=o at gt v t
    interval_cases o <;> norm_num [Nat.choose] at t <;> omega
  have sr : (B r).card=6 := by have := big _ mr;omega
  let J := I.erase r
  have jc : J.card=25 := by unfold J;rw [card_erase_of_mem mr,c]
  have sub : J ⊆ I := erase_subset _ _
  have t : 103 ≤ weight J B := by
    unfold weight at w ⊢
    rw [← add_sum_erase _ _ mr,sr] at w
    unfold J;omega
  have a (i) (mi : i ∈ J) : (B i ∩ B r).card ≤ 2 :=
    h.meet _ (sub mi) _ mr (mem_erase.mp mi).1
  by_cases bx : ∃ j ∈ J, 5 ≤ (B j \ B r).card
  · obtain ⟨j,mj,b5⟩ := bx
    have cover : B j \ B r = X \ B r :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff (h.sub _ (sub mj)) (Subset.refl _))
        (by rw [card_sdiff_of_subset (h.sub _ mr),k,sr];exact b5)
    have t1 : (B j \ B r).card=5 := by rw [cover,card_sdiff_of_subset (h.sub _ mr),k,sr]
    let L := J.erase j
    have lc : L.card=24 := by unfold L;rw [card_erase_of_mem mj,jc]
    have out (i) (mi : i ∈ L) : B i \ B r ⊆ B i ∩ B j := by
      intro x mx
      have s : x ∈ B j \ B r := by
        rw [cover];exact mem_sdiff.mpr ⟨h.sub _ (sub (mem_erase.mp mi).2) (mem_sdiff.mp mx).1,(mem_sdiff.mp mx).2⟩
      exact mem_inter.mpr ⟨(mem_sdiff.mp mx).1,(mem_sdiff.mp s).1⟩
    have meet (i) (mi : i ∈ L) : (B i ∩ B j).card ≤ 2 :=
      h.meet _ (sub (mem_erase.mp mi).2) _ (sub mj) (mem_erase.mp mi).1
    have s (i) (mi : i ∈ L) : (B i).card ≤ 4 := by
      have b := (card_le_card (out i mi)).trans (meet i mi)
      have := a i (mem_erase.mp mi).2
      have := card_sdiff_add_card_inter (B i) (B r)
      omega
    have total := sum_le_card_nsmul L (fun i => (B i).card) 4 s
    rw [lc,smul_eq_mul] at total
    have tj : 103 ≤ (B j).card + ∑ i ∈ L, (B i).card := by rw [show (B j).card + ∑ i ∈ L, (B i).card = weight J B from add_sum_erase J (fun i => (B i).card) mj];exact t
    have gj := big j (sub mj)
    omega
  push Not at bx
  have q := tripleBudget (restrictPack h sub) (B r) 1 2 rfl
  simp only [Nat.choose_one_right,sr,card_sdiff_of_subset (h.sub r mr),k] at q
  let T := X \ B r
  have tc : T.card=5 := by unfold T;rw [card_sdiff_of_subset (h.sub r mr),k,sr]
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
  let R (i : V) := 14+(B i ∩ B r).card*(B i \ B r).card.choose 2+
      2*(if (B i \ B r).card=4 then 1 else 0)
  have each (i) (mi : i ∈ J) : 4*(B i).card ≤ R i := by
    have v := a _ mi
    have u := bx _ mi
    unfold R
    rw [← card_sdiff_add_card_inter (B i) (B r)]
    generalize (B i ∩ B r).card=m at v ⊢
    generalize (B i \ B r).card=n at u ⊢
    interval_cases m <;> interval_cases n <;> decide
  have y := sum_le_sum each
  have b := y
  unfold R at y
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,jc,← card_filter] at y
  norm_num [Nat.choose] at q
  unfold weight at t
  have exactJ : (∑ i ∈ J, (B i).card)=103 := by omega
  have w0 : weight I B=109 := by
    unfold weight
    rw [← add_sum_erase _ _ mr,sr]
    change 6 + (∑ i ∈ J, (B i).card)=109
    omega
  have shape (i) (mi : i ∈ J) : ((B i).card=4 ∨ (B i).card=5) ∧
      ((B i \ B r).card=4 → (B i ∩ B r).card=0 ∧ (B i).card=4) := by
    have eq : 4*(B i).card=R i := by
      by_contra ne
      have strict := sum_lt_sum each ⟨i,mi,lt_of_le_of_ne (each i mi) ne⟩
      unfold R at strict
      simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,jc,← card_filter] at strict
      omega
    have v := a _ mi
    have u := bx _ mi
    unfold R at eq
    rw [← card_sdiff_add_card_inter (B i) (B r)] at eq ⊢
    generalize (B i ∩ B r).card=p at v eq ⊢
    generalize (B i \ B r).card=o at u eq ⊢
    interval_cases p <;> interval_cases o <;> first | decide | norm_num [Nat.choose] at eq
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (J.filter (fun i => (B i \ B r).card=4)).card by omega)
  obtain ⟨u,v⟩ := mem_filter.mp mj
  obtain ⟨ds,sj⟩ := (shape _ u).2 v
  have inc := specialLabel h k mr (sub u) sr sj ds
  have all (i) (mi : i ∈ I) : (B i).card=4 ∨ (B i).card=5 ∨ i=r := by
    by_cases e : i=r
    · exact Or.inr (Or.inr e)
    have := (shape _ (mem_erase.mpr ⟨e,mi⟩)).1
    tauto
  have a1 := sum_congr (s₁:=I) rfl (f:=fun i => (B i).card) (g:=fun i =>
    4+(if (B i).card=5 then 1 else 0)+(if i=r then 2 else 0)) (by
    intro i m;have := all _ m;split_ifs <;> grind)
  have a2 := sum_congr (s₁:=I) rfl (f:=fun i => (B i).card+(if (B i).card=4 then 1 else 0))
    (g:=fun i => 5+(if i=r then 1 else 0)) (by
    intro i m;have := all _ m;split_ifs <;> grind)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,c,sum_ite_eq',if_pos mr] at a1 a2
  rw [← card_filter] at a1 a2
  unfold weight at w0
  exact ⟨w0,inc,by omega,by omega⟩
#print axioms six11
end G27
