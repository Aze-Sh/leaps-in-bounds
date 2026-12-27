import Donor339
open Finset Z R2
namespace Span
set_option maxHeartbeats 4200000
variable {A : Mat30} {i : V}
theorem low (f : Free A) (k : d A i ≤9) :
    2*cost A i+31*d A i+send A i ≤ 2*(d A i*(d A i-1))+353 ∧
    2*cost A i+30*d A i+send A i ≤ 2*(d A i*(d A i-1))+348 := by
  have v := smallK (packRow A f i) k
  rw [show (univ.erase i).card=29 by simp] at v
  change 3*cost A i ≤ (d A i).choose 3+29*8 at v
  have u : send A i ≤ d A i * 4 := by
    apply sum_le_card_nsmul (n:=4)
    intro j _
    unfold coin
    split_ifs <;> decide
  have g : 8 ≤ d A i → send A i=0 := fun l => none A i l (by omega)
  generalize d A i=j at k v u g ⊢
  interval_cases j <;> norm_num [Nat.choose] at v u g ⊢ <;> omega

theorem left (a : LeftCases) (f : Free A) (m : total A=339) (blank : Blank A) (i : V) :
    2*cost A i+31*d A i+send A i+(if i=dummy then 353 else 0) ≤
    2*(d A i*(d A i-1))+353+recv A i := by
  by_cases ne : i=dummy
  · subst i
    simp [send,cost,d,weight,show row A dummy=∅ from blank]
  rw [if_neg ne,add_zero]
  by_cases lo : d A i ≤9
  · exact (low f lo).1.trans (Nat.le_add_right _ _)
  by_cases th : d A i=13
  · have z := large f blank ne (show 13≤d A i by omega)
    have u := give13 f th (m:=125) (by decide) (by omega) (by
      intro x mx r
      exact (aroundBlank (trFree f) blank r.1 (show i ∈ row (tr A) x by simpa [row,tr] using mx) r.2.2).2 th)
    rw [th];omega
  rw [none A i (by omega) th,add_zero]
  by_cases big : 14≤d A i
  · have z := large f blank ne (show 13≤d A i by omega)
    have lm : d A i≤30 := (card_le_univ _).trans (by simp)
    generalize d A i=k at lm z big ⊢
    interval_cases k <;> norm_num at z ⊢ <;> omega
  have v := startBound f blank ne (show d A i≤12 by omega)
  by_cases ten : d A i=10
  · rw [ten] at v ⊢
    by_cases eq : cost A i=112
    · have := receive10 f blank ne ten eq;omega
    omega
  by_cases el : d A i=11
  · rw [el] at v ⊢
    by_cases l : ∃ x ∈ row A i,d (tr A) x≤7
    · obtain ⟨x,mx,dx⟩ := l
      have := collect x mx dx
      omega
    push Not at l
    have z : cost A i≠117 := fun w => noLeft11 a f blank m ne el w l
    omega
  have tw : d A i=12 := by omega
  have z := maxLeft12 a f blank m ne tw
  rw [tw];omega

theorem right (a : RightCases) (f : Free A) (m : total A=339) (blank : Blank (tr A)) (i : V) :
    2*cost A i+30*d A i+send A i ≤ 2*(d A i*(d A i-1))+348+recv A i := by
  by_cases lo : d A i≤9
  · exact (low f lo).2.trans (Nat.le_add_right _ _)
  by_cases q : d A i=13
  · have b := Mark.costLarge A f i (by omega)
    have z := give13 f q (m:=129) (by decide) (by omega) (by
      intro x mx r
      exact (G30.around (trFree f) r.1 (show i ∈ row (tr A) x by simpa [row,tr] using mx) r.2.2).2 q)
    rw [q];omega
  rw [none A i (by omega) q,add_zero]
  have u := nonneg A (by decide) (by decide) f i
  unfold bill money R2.b at u
  by_cases ten : d A i=10
  · rw [ten]
    by_cases ge : 115≤cost A i
    · have := Mark.lowPaid f ten ge
      have := buyer A i
      omega
    omega
  by_cases el : d A i=11
  · rw [el] at u ⊢
    by_cases l : ∃ x ∈ row A i,d (tr A) x≤7
    · obtain ⟨x,mx,sm⟩ := l
      have := collect x mx sm
      omega
    push Not at l
    have n : cost A i≠121 := by
      intro bad
      obtain ⟨x,mx,g⟩ := G30.no121 f el bad
      have := l _ mx
      omega
    have n2 : cost A i≠120 := fun bad => noRight11 a f m blank i el bad l
    omega
  by_cases tw : d A i=12
  · have z := tight128 f m blank i tw
    have v : cost A i≠127 := noRight12 a f m blank i tw
    rw [tw];omega
  have d0 : 14 ≤ d A i := by omega
  have v := Mark.costLarge A f i (by omega)
  have lim : d A i≤30 := (card_le_univ _).trans (by simp)
  generalize d A i=k at d0 v lim ⊢
  interval_cases k <;> norm_num at v ⊢ <;> omega

theorem stop (a : LeftCases) (b : RightCases) (f : Free A) (m : total A=339) (blank : Blank A) :
    False := by
  have mt := (trTotal A).trans m
  have l := sum_le_sum (s:=univ) (fun i _ => left a f m blank i)
  have r := sum_le_sum (s:=univ) (fun i _ => right b (trFree f) mt blank i)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,exchange,
    sum_ite_eq',mem_univ,if_true,show tr (tr A)=A from rfl] at l r
  have h : ∑ i,d A i=339 := m
  have g : ∑ i,d (tr A) i=339 := mt
  have a1 : (∑ i,d A i*(d A i-1))=∑ j : V,cost (tr A) j := (costSum (tr A)).symm
  have b1 : (∑ i,d (tr A) i*(d (tr A) i-1))=∑ j : V,cost A j := (costSum A).symm
  change 2*(∑ i : V,cost A i)+31*(∑ i : V,d A i)+(∑ i : V,send A i)+353 ≤
    2*(∑ i : V,d A i*(d A i-1))+30*353+(∑ i : V,send (tr A) i) at l
  change 2*(∑ i : V,cost (tr A) i)+30*(∑ i : V,d (tr A) i)+(∑ i : V,send (tr A) i) ≤
    2*(∑ i : V,d (tr A) i*(d (tr A) i-1))+30*348+(∑ i : V,send A i) at r
  rw [a1,h] at l
  rw [b1,g] at r
  omega
#print axioms stop
end Span
