import Charge4
import Sharp12
import Earlier27
open Finset Z R2
namespace R4
set_option maxHeartbeats 4000000
def NoNine : Prop := ∀ (X : Finset V) (I : Finset V) (B : V → Finset V), Pack X I B →
    X.card=12 → I.card=26 → weight I B=116 →
    ∀ J ⊆ I, J.card=9 → (∀ i ∈ J, ∀ j ∈ J, i≠j → (B i ∩ B j).card ≤ 1) → False

theorem cap13 (cert : NoNine) {X : Finset V} {I : Finset V} {B : V → Finset V}
    (h : Pack X I B) (x : X.card=13) (c : I.card=26) : weight I B ≤ 124 := by
  obtain ⟨y,my,lo⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have lower := sum_le_sum lo
  rw [sum_const,smul_eq_mul,loadTotal h.sub,x] at lower
  have e : (X.erase y).card = 12 := by rw [card_erase_of_mem my,x]
  have w := weightErase y I B
  have q := packDelete h y
  have u := sharp12 q e c
  by_contra! bad
  apply cert _ _ _ q e c (by omega) (I.filter (y ∈ B ·)) (filter_subset _ _) (by
    change load I B y=9
    omega)
  intro i mi j mj ne
  obtain ⟨a,b⟩ := mem_filter.mp mi
  obtain ⟨d,f⟩ := mem_filter.mp mj
  have t := card_erase_add_one (mem_inter.mpr ⟨b,f⟩)
  have l := h.meet i a j d ne
  rw [show (B i).erase y ∩ (B j).erase y = (B i ∩ B j).erase y by ext;simp;tauto]
  omega

theorem ordinary (cert : NoNine) (A : M) (f : Free A) (i : V)
    (bad : ¬ Good A i) :
    (d A i=10 ∧ cost A i=104) ∨ (d A i=11 ∧ (cost A i=109 ∨ cost A i=110)) ∨
    (d A i=12 ∧ cost A i=116) := by
  obtain ⟨u,t,v,y⟩ := estimates A i
  have m := packRow A f i
  have c : (univ.erase i).card = 26 := by simp
  have l : d A i ≤ 27 := (card_le_univ _).trans (by simp)
  unfold Good charge at bad
  by_cases a : 13 ≤ d A i
  · have b := grow m (u:=124) a (fun _ _ p e => cap13 cert p e c)
    change cost A i ≤ 124+(d A i-13)*(124/13) at b
    generalize d A i=k at l a b u v bad ⊢
    interval_cases k <;> norm_num [p] at bad b ⊢ <;> omega
  by_cases b : d A i=9
  · have h : cost A i ≤ 96 := capNine m b c
    rw [b] at bad v
    norm_num [p] at bad
    omega
  by_cases z : d A i=12
  · have h : cost A i ≤ 116 := sharp12 m z c
    rw [z] at bad u
    norm_num [p] at bad
    omega
  have e : cost A i ≤ lim 27 (d A i) := early node0_0 27 (Or.inr rfl) m c
  generalize d A i=k at l a b z u v bad e ⊢
  interval_cases k <;> norm_num [p,lim,Nat.choose] at bad e ⊢ <;> omega
end R4
