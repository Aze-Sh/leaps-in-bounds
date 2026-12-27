import Lines310
open Finset Z R2
namespace D310
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
variable {A : M} {i j : P}

def Limits (A : M) : Prop := ∀ i,cost A i ≤ cap (d A i)
def output (k : ℕ) := w k*q k

theorem amt (A : M) (i : P) :
    cost A i + Neg A i = 10*d A i + Zed A i := by
  rw [←occCost,occ,Neg,Zed,←sum_add_distrib]
  have e (j) (mj : j∈row A i) :
      (out A i j).card + l (d (tr A) j) = 10+w (d (tr A) j) := by
    have u : (out A i j).card+1=d (tr A) j :=
      card_erase_add_one (show i∈row (tr A) j by simpa [row,tr] using mj)
    unfold l w
    omega
  rw [sum_congr rfl e,sum_add_distrib,sum_const,smul_eq_mul,mul_comm 10]
  rfl

theorem capId {k : ℕ} (u : k≤28) :
    cap k+q k = 10*k+sm k+2*mid k ∧
    q k ≤ hi k*q k ∧ hi k*(sm k+2*mid k)=0 := by
  interval_cases k <;> decide

theorem phiId {k : ℕ} (u : k≤28) :
    k*(k-1)+121=phi k+21*k := by
  interval_cases k <;> decide

theorem massId (m : total A=311) : ∑ i,cost A i = 3143+C (tr A) phi := by
  have z := sum_congr (s₁:=univ) rfl (fun i _ => phiId (dBound (tr A) i))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
      ←mul_sum,show (∑ i, d (tr A) i)=311 from (trTotal A).trans m] at z
  rw [costSum]
  change (∑ i, (row (tr A) i).card*((row (tr A) i).card-1))+28*121=C (tr A) phi+21*311 at z
  omega

theorem limitSum (h : Limits A) (m : total A=311) :
    33+C (tr A) phi+C A q ≤ C A sm+2*C A mid := by
  have r := sum_le_sum (s:=univ) (fun i _ => show cost A i+q (d A i) ≤ _ from
    (Nat.add_le_add_right (h i) (q (d A i))).trans_eq (capId (dBound A i)).1)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
      show (∑ i,d A i)=311 from m,massId m] at r
  unfold C at *
  omega

theorem negCap (A : M) (i : P) : Neg A i ≤ C (tr A) l := sum_le_sum_of_subset (subset_univ _)

theorem qCap (h : Limits A) (i : P) : q (d A i) ≤ Neg A i := by
  have a := h i
  have b := amt A i
  unfold q
  omega

theorem highLocal (h : Limits A) (i : P) :
    hi (d A i)*Zed A i+q (d A i) ≤ hi (d A i)*C (tr A) l := by
  obtain ⟨b,c,e⟩ := capId (dBound A i)
  have r := amt A i
  have s := h i
  have u := negCap A i
  unfold hi at *
  split_ifs at * <;> omega

theorem highGlobal (h : Limits A) :
    highSum A+C A q ≤ C A hi*C (tr A) l := by
  have r := sum_le_sum (s:=univ) (fun i _ => highLocal h i)
  rw [sum_add_distrib,← sum_mul] at r
  exact r

theorem lowFirst (h : Limits A) (m : total A=311) :
    33+C (tr A) phi+C A q ≤ lowSum A+2*C A mid := by
  have l (i : P) : cost A i+q (d A i) ≤ 10*d A i+lo (d A i)*Zed A i+2*mid (d A i) := by
    have u := amt A i
    have v := h i
    obtain ⟨c,d0,_⟩ := capId (dBound A i)
    unfold lo hi sm mid at *
    split_ifs at * <;> omega
  have a := sum_le_sum (s:=univ) (fun i _ => l i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
      show (∑ i,d A i)=311 from m,massId m] at a
  change 3143+C (tr A) phi+C A q ≤ 10*311 + lowSum A + 2*C A mid at a
  omega

theorem lowSecond (h : Limits (tr A)) :
    C (tr A) output + C A lo*C (tr A) w ≤ lowSum A+C A l*C (tr A) w := by
  have sb (i : P) : Zed A i ≤ C (tr A) w := sum_le_sum_of_subset (subset_univ _)
  have point (i : P) : l (d A i)*Zed A i + lo (d A i)*C (tr A) w ≤
      lo (d A i)*Zed A i + l (d A i)*C (tr A) w := by
    have e : lo (d A i)≤l (d A i) := by unfold lo l;split <;> omega
    have t := Nat.mul_le_mul_right (C (tr A) w - Zed A i) e
    rw [Nat.mul_sub,Nat.mul_sub] at t
    have u := Nat.mul_le_mul_left (lo (d A i)) (sb i)
    have v := Nat.mul_le_mul_left (l (d A i)) (sb i)
    omega
  have x := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [sum_add_distrib,←sum_mul,sum_add_distrib,←sum_mul] at x
  have a := sum_le_sum (s:=univ)
      (fun j _ => Nat.mul_le_mul_left (w (d (tr A) j)) (qCap h j))
  rw [show (∑ j,w (d (tr A) j)*Neg (tr A) j) = ∑ i,l (d A i)*Zed A i from
    (across A (fun i => l (d A i)) (fun j => w (d (tr A) j))).symm] at a
  exact le_trans (Nat.add_le_add_right a _) x
#print axioms limitSum
#print axioms highGlobal
#print axioms lowFirst
#print axioms lowSecond
end D310
