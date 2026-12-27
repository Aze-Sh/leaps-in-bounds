import Degree348
open Finset Z R2
namespace Best
open Mark (M P send recv costLarge noPay lowPaid giveThirteen conserved)
set_option maxHeartbeats 3400000
variable {A : M}
theorem tight (a : Better) (f : Free A) (m : total A=348) (i : P) :
    2*cost A i+30*d A i+send A i = 2*(d A i*(d A i-1))+348+recv A i := by
  by_contra bad
  have l := sum_lt_sum (s:=univ) (fun i _ => rule a f m i)
    ⟨i,mem_univ _,lt_of_le_of_ne (rule a f m i) bad⟩
  have t := (trTotal A).trans m
  have r := sum_le_sum (s:=univ) (fun i _ => rule a (trFree f) t i)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,conserved,
    show tr (tr A)=A from rfl] at l r
  have aa : (∑ i : P,d A i*(d A i-1))=∑ j : P,cost (tr A) j := (costSum (tr A)).symm
  have bb : (∑ i : P,d (tr A) i*(d (tr A) i-1))=∑ j : P,cost A j := (costSum A).symm
  have h : ∑ i : P,d A i=348 := m
  have g : ∑ i : P,d (tr A) i=348 := t
  rw [aa,h] at l
  rw [bb,g] at r
  omega

theorem range (a : Better) (f : Free A) (m : total A=348) (i : P) : 10≤d A i ∧ d A i≤13 := by
  have pk := packRow A f i
  have c : (univ.erase i).card=29 := by simp
  have u := tight a f m i
  by_cases lo : d A i≤9
  · have v := smallK pk lo
    rw [c] at v
    change 3*cost A i ≤ (d A i).choose 3+29*8 at v
    have s : send A i ≤ d A i*4 := by
      apply sum_le_card_nsmul (n:=4)
      intro j _
      unfold Mark.unit
      split_ifs <;> decide
    have g : 8≤d A i → send A i=0 := fun l => noPay A i l (by omega)
    generalize d A i=j at lo v s g u ⊢
    interval_cases j <;> norm_num [Nat.choose] at v s g u ⊢ <;> omega
  refine ⟨by omega,?_⟩
  by_contra! hi
  have v := costLarge A f i (by omega)
  have lim : d A i≤30 := (card_le_univ _).trans (by simp)
  rw [noPay A i (by omega) (by omega)] at u
  generalize d A i=k at hi v lim u
  interval_cases k <;> norm_num at u v <;> omega

theorem zero (a : Better) (f : Free A) (m : total A=348) (i : P) : send A i=0 := by
  have lo := range a f m i
  by_cases k : d A i=13
  case neg => exact noPay A i (by omega) k
  by_contra z
  obtain ⟨x,mx,r⟩ : ∃ x ∈ row A i, Mark.receives (tr A) x i := by
    by_contra! no
    apply z
    exact sum_eq_zero (by intro x mx;simp [Mark.unit,k,no x mx])
  have c : cost A i≤129 := (G30.around (trFree f) r.1
    (show i ∈ row (tr A) x by simpa [row,tr] using mx) r.2.2.2).2 k
  have u := sum_le_sum (s:=row A i)
    (f:=fun x => (out A i x).card+3*Mark.unit A i x) (g:=fun _ => 12) (by
      intro j mj
      have b := (range a (trFree f) ((trTotal _).trans m) j).2
      have t : (out A i j).card+1=d (tr A) j :=
        card_erase_add_one (show i ∈ row (tr A) j by simpa [tr,row] using mj)
      unfold Mark.unit
      rw [if_neg (show ¬d A i≤7 by omega)]
      split
      next req => have := req.1;omega
      next => omega)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,show (row A i).card=13 from k] at u
  change occ A i (row A i)+3*send A i ≤ 13*12 at u
  rw [occCost] at u
  have t := tight a f m i
  rw [k] at t
  omega

theorem regularCost (a : Better) (f : Free A) (m : total A=348) (i : P) :
    cost A i+15*d A i = d A i*(d A i-1)+174 := by
  have t := tight a f m i
  have v := single_le_sum (s:=univ) (f:=recv A) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [conserved,sum_eq_zero (fun j _ => zero a (trFree f) ((trTotal _).trans m) j)] at v
  rw [zero a f m i] at t
  omega
#print axioms regularCost
end Best
