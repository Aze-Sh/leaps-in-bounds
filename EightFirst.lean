import Independent
open Finset Z
namespace Sharp
abbrev V := Fin 29
set_option maxHeartbeats 3500000
variable {X I L : Finset V} {B : V → Finset V}
def Linear (L : Finset V) (B : V → Finset V) :=
  ∀ i ∈ L, ∀ j ∈ L, i≠j → (B i ∩ B j).card ≤ 1

theorem maxLoad (h : Pack X I B) (hx : X.card=12) (ls : L ⊆ I)
    (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B)
    (x : V) (mx : x ∈ X) : load L B x ≤ 3 := by
  let J := L.filter (x ∈ B ·)
  have dis : (↑J : Set V).PairwiseDisjoint (fun i => (B i).erase x) := by
    intro i mi j mj ne
    have p := mem_filter.mp (show i ∈ J from mi)
    have q := mem_filter.mp (show j ∈ J from mj)
    apply disjoint_left.mpr
    intro y yi yj
    exact (mem_erase.mp yi).1 ((card_le_one.mp (lin _ p.1 _ q.1 ne)) y
      (mem_inter.mpr ⟨(mem_erase.mp yi).2,(mem_erase.mp yj).2⟩) x (mem_inter.mpr ⟨p.2,q.2⟩))
  have b := card_le_card (show J.biUnion (fun i => (B i).erase x) ⊆ X.erase x by
    exact biUnion_subset.mpr fun i mi => erase_subset_erase x (h.sub i (ls (mem_filter.mp mi).1)))
  rw [card_biUnion dis, card_erase_of_mem mx,hx] at b
  have q : ∑ i ∈ J, ((B i).erase x).card = J.card*3 := by
    apply sum_eq_card_nsmul
    intro i mi;obtain ⟨fi,gi⟩ := mem_filter.mp mi
    rw [card_erase_of_mem gi,four i fi]
  change J.card ≤ 3
  omega

theorem inner (h : Pack X I B) (hx : X.card=12) (ls : L ⊆ I)
    (lc : L.card=8) (four : ∀ i ∈ L, (B i).card=4) (lin : Linear L B) :
    ∃ Y ⊆ X, Y.card=4 ∧ ∀ i ∈ L, (B i ∩ Y).card ≤ 1 := by
  have sm := maxLoad h hx ls four lin
  let slack (x) := 3-load L B x
  have a := sum_congr (s₁:=X) rfl (f:=fun x => slack x + load L B x)
    (g:=fun _ => 3) (fun x m => Nat.sub_add_cancel (sm x m))
  rw [sum_add_distrib,loadTotal (B:=B) (fun _ m => h.sub _ (ls m)),sum_const,hx,smul_eq_mul] at a
  have w : weight L B=L.card*4 := sum_eq_card_nsmul four
  have d : ∑ x ∈ X, slack x = 4 := by omega
  have each (i) (m : i ∈ L) : 1 ≤ ∑ x ∈ B i, slack x := by
    have u := sum_le_card_nsmul (L.erase i) (fun j => (B i ∩ B j).card) 1
      (fun j mj => lin i m j (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm)
    rw [smul_eq_mul,card_erase_of_mem m,lc] at u
    have t := sum_congr (s₁:=B i) rfl (f:=fun x => slack x + load L B x)
      (g:=fun _ => 3) (fun x mx => Nat.sub_add_cancel (sm x (h.sub _ (ls m) mx)))
    rw [sum_add_distrib,sumLoads,← add_sum_erase _ _ m,inter_self,four i m,
        sum_const,smul_eq_mul,four i m] at t
    omega
  have tot : (∑ i ∈ L, ∑ x ∈ B i, slack x) = ∑ x ∈ X, slack x * load L B x := by
    unfold load
    simp only [card_filter,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm (s:=X)]
    refine sum_congr rfl ?_
    intro i mi
    rw [← sum_filter, show X.filter (fun x => x ∈ B i)=B i by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (h.sub _ (ls mi))]]
  have upper (x) (mx : x ∈ X) : slack x * load L B x ≤ 2*slack x := by
    have l := sm x mx
    unfold slack
    generalize load L B x=t at l ⊢
    interval_cases t <;> decide
  have p := sum_le_sum upper
  rw [← mul_sum,d,← tot] at p
  have exactOne (i) (m : i ∈ L) : (∑ x ∈ B i, slack x)=1 := by
    by_contra ne
    have t := sum_lt_sum each ⟨i,m,lt_of_le_of_ne (each _ m) (Ne.symm ne)⟩
    rw [sum_const,smul_eq_mul,lc] at t
    omega
  have eql (x) (m : x ∈ X) : slack x * load L B x = 2*slack x := by
    by_contra ne
    have u := sum_lt_sum upper ⟨x,m,lt_of_le_of_ne (upper x m) ne⟩
    have v := sum_le_sum each
    rw [← mul_sum,d,← tot] at u
    rw [sum_const,smul_eq_mul,lc] at v
    omega
  let Y := X.filter fun x => load L B x=2
  have eq (x) (m : x ∈ X) : slack x = if load L B x=2 then 1 else 0 := by
    have e := eql x m
    have l := sm x m
    unfold slack at *
    generalize load L B x=t at l e ⊢
    interval_cases t <;> first | decide | omega
  refine ⟨Y,filter_subset _ _,?_,?_⟩
  · rw [sum_congr rfl eq,← card_filter] at d;exact d
  intro i m
  have v := exactOne i m
  rw [sum_congr rfl (fun x mx => eq x (h.sub _ (ls m) mx)),← card_filter] at v
  have e : B i ∩ Y=(B i).filter (fun x => load L B x=2) := by
    ext x
    simp [Y]
    exact fun a => by have := h.sub _ (ls m) a;tauto
  rw [e,v]
end Sharp
