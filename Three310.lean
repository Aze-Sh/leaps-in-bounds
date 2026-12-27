import Lines310
open Finset Z R2
namespace D310
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
variable {A : M} {i j : P}

def tau (A : M) := (52+C A l)/9-2
def fp (k : ℕ) := (w k).choose 2
def sp (k : ℕ) := w k*fp k
def gp (k : ℕ) := (k-2)*(w k).choose 3

set_option maxHeartbeats 80000
theorem pBound (f : Free A) (j k : P) (ne : j≠k) :
    (row (tr A) j ∩ row (tr A) k).card ≤ tau A+2 := by
  have v := pairInter (trFree f) j k ne
  change _ ≤ (52+C A l)/9 at v
  unfold tau
  omega
theorem eBound (A : M) (i : P) :
    reach univ (row (tr A)) (fun j => w (d (tr A) j)) i = Zed A i := by
  rw [Zed,row,sum_filter]
  unfold reach
  apply sum_congr rfl
  intro j _
  simp only [show i ∈ row (tr A) j ↔ A i j = true by simp [row,tr]]
theorem gBound (A : M) (j : P) :
    (row (tr A) j).card*(w (d (tr A) j)).choose 3 =
      gp (d (tr A) j) + 2*(w (d (tr A) j)).choose 3 := by
  change d (tr A) j * _ = _
  unfold gp
  by_cases h : 2 ≤ d (tr A) j
  · rw [← add_mul,Nat.sub_add_cancel h]
  rw [show w (d (tr A) j)=0 by unfold w;omega]
  simp
theorem weighted (f : Free A) :
    tripleSum A + tau A*C (tr A) sp ≤ 2*(C (tr A) w).choose 3 +
      tau A*C (tr A) w*C (tr A) fp + C (tr A) gp := by
  have u := three (I:=univ) (B:=row (tr A)) (S:=univ) (t:=tau A)
    (fun j => w (d (tr A) j)) (fun _ _ => subset_univ _)
    (fun j _ k _ => pBound f j k)
    (fun j _ k _ i _ => tripleInter (trFree f) j k i)
  simp only [eBound,gBound] at u
  rw [sum_add_distrib,←mul_sum] at u
  rw [← Nat.add_assoc _ (∑ x,gp (d (tr A) x))] at u
  unfold tripleSum C sp fp
  exact Nat.le_of_add_le_add_right u
theorem slopes (z : ℕ) :
    z ≤ z.choose 3 + 2 ∧ 3*z ≤ z.choose 3 + 8 ∧
    15*z ≤ z.choose 3 + 70 ∧ 21*z ≤ z.choose 3 + 112 := by
  induction z with
  | zero => decide
  | succ z ih =>
    by_cases a : z≤6
    · interval_cases z <;> decide
    have b : 21≤z.choose 2 := Nat.choose_le_choose 2 (by omega : 7≤z)
    rw [show z.succ.choose 3=z.choose 2+z.choose 3 from Nat.choose_succ_succ z 2]
    omega

theorem slopeEach (k z : ℕ) :
    14*(lo k*z)+z ≤ z.choose 3 + 70*lo k + 2*mid k + hi k*z ∧
    18*(lo k*z)+3*z ≤ z.choose 3 + 112*lo k + 8*(mid k+hi k) ∧
    2*(lo k*z)+z ≤ z.choose 3 + 8*lo k + 2*mid k + hi k*z := by
  have h := slopes z
  unfold lo mid hi
  split_ifs <;> omega

theorem cuts (A : M) :
    14*lowSum A + C (tr A) (fun k => w k*k) ≤
      tripleSum A + 70*C A lo + 2*C A mid + highSum A ∧
    18*lowSum A + 3*C (tr A) (fun k => w k*k) ≤
      tripleSum A + 112*C A lo + 8*(C A mid + C A hi) ∧
    2*lowSum A + C (tr A) (fun k => w k*k) ≤
      tripleSum A + 8*C A lo + 2*C A mid + highSum A := by
  rw [←zTotal]
  have a := sum_le_sum (s:=univ) (fun i _ => (slopeEach (d A i) (Zed A i)).1)
  have b := sum_le_sum (s:=univ) (fun i _ => (slopeEach (d A i) (Zed A i)).2.1)
  have c := sum_le_sum (s:=univ) (fun i _ => (slopeEach (d A i) (Zed A i)).2.2)
  simp only [sum_add_distrib,←mul_sum] at a b c
  exact ⟨a,b,c⟩
#print axioms weighted
#print axioms cuts
end D310
