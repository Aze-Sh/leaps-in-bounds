import Balance310
open Finset Z R2
namespace D310
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
variable {A : M} {i j : P}

def Basic (A : M) : Prop :=
  ∀ i,(d A i=11 → ∀ j∈row A i,8≤d (tr A) j) → cost A i≤cap (d A i)
def tiny (k : ℕ) := if k≤7 then 1 else 0
def fee (k : ℕ) := k*(k-1)+167-(15*k+cap k+tiny k*k)
def extraFee (k : ℕ) := fee k-w k
def alerts (A : M) (i : P) := ∑ j∈row A i,tiny (d (tr A) j)

theorem feeTable {k : ℕ} (p : k≤28) :
    15*k+cap k+fee k+tiny k*k ≤ k*(k-1)+167 ∧
    fee k = w k+extraFee k ∧
    (k≤8 → 18 ≤ extraFee k+l k+3) ∧ (17≤k → 18≤fee k) := by
  interval_cases k <;> decide

theorem posTotal (m : total A=311) : C A w = C A l+3 := by
  have r := sum_congr (s₁:=univ) rfl (fun i _ =>
    show w (d A i)+11=l (d A i)+d A i by unfold w l;omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      sum_add_distrib,show (∑ i, d A i)=311 from m] at r
  change C A w+28*11=C A l+311 at r
  omega

theorem deficit (b : Basic A) (m : total A=311) : 2≤C (tr A) l := by
  obtain ⟨i,gi⟩ : ∃ i,12≤d A i := by
    by_contra! no
    have a := sum_le_card_nsmul (univ : Finset P) (d A) 11 (fun i _ => by have := no i;omega)
    rw [smul_eq_mul,card_univ,Fintype.card_fin,show (∑ i,d A i)=311 from m] at a
    omega
  have p := b i (by omega)
  have v := dBound A i
  have q : cap (d A i)+2 ≤ 10*d A i := by
    generalize d A i=k at gi v ⊢
    interval_cases k <;> decide
  have u := amt A i
  have a := negCap A i
  omega

theorem feeLow (m : total A=311) (p : 2≤C A l) : 5≤C A fee := by
  have f := sum_le_sum (s:=univ)
    (fun i _ => show w (d A i)≤fee (d A i) by have := (feeTable (dBound A i)).2.1; omega)
  have v : C A w ≤ C A fee := f
  have := posTotal m
  omega

theorem alertsTotal (A : M) : (∑ i,alerts A i) = C (tr A) (fun k => tiny k*k) := by
  have u := across A (fun _ => 1) (fun j => tiny (d (tr A) j))
  simpa [C,d,alerts] using u

theorem localFee (b : Basic A) (f : Free A) (i : P) :
    15*d A i + cost A i + fee (d A i) + tiny (d A i)*d A i ≤
      d A i*(d A i-1)+167+alerts A i := by
  have a := (feeTable (dBound A i)).1
  by_cases ready : d A i=11 → ∀ j∈row A i,8≤d (tr A) j
  · have := b i ready
    omega
  push Not at ready
  obtain ⟨k,j,mj,lo⟩ := ready
  have p := single_le_sum (f:=fun j => tiny (d (tr A) j)) (fun _ _ => Nat.zero_le _) mj
  have r : 1≤alerts A i := le_trans (show 1≤tiny (d (tr A) j) by unfold tiny;rw [if_pos (by omega)]) p
  have e := nonneg A (by decide) (by decide) f i
  rw [bill,money,R2.b,k] at e
  rw [k] at a ⊢
  change 15*11+112+fee 11+tiny 11*11 ≤ _ at a
  omega

theorem sideFee (b : Basic A) (f : Free A) (m : total A=311) :
    15*311+(∑ i,cost A i)+C A fee+C A (fun k => tiny k*k) ≤
      (∑ j,cost (tr A) j)+28*167+C (tr A) (fun k => tiny k*k) := by
  have p := sum_le_sum (s:=univ) (fun i _ => localFee b f i)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←mul_sum] at p
  rw [show (∑ i,d A i)=311 from m,alertsTotal] at p
  rw [costSum (tr A)]
  exact p

theorem jointFee (a : Basic A) (b : Basic (tr A)) (f : Free A) (m : total A=311) :
    C A fee+C (tr A) fee ≤22 := by
  have x := sideFee a f m
  have y := sideFee b (trFree f) ((trTotal A).trans m)
  rw [show tr (tr A)=A from rfl] at y
  omega

theorem rangeAll (m : total A=311) (u : C A fee≤17) (i : P) : 9≤d A i ∧ d A i≤16 := by
  have v := sum_congr (s₁:=univ) rfl (fun j _ => (feeTable (dBound A j)).2.1)
  rw [sum_add_distrib] at v
  change C A fee=C A w+C A extraFee at v
  have e : extraFee (d A i)≤C A extraFee := single_le_sum
    (f:=fun j=>extraFee (d A j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have t : l (d A i) ≤ C A l := single_le_sum
    (f:=fun j=>l (d A j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have g : fee (d A i)≤C A fee := single_le_sum
    (f:=fun j=>fee (d A j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨c,d0⟩ := (feeTable (dBound A i)).2.2
  have := posTotal m
  omega

theorem basicToLimits (a : Basic A) (m : total (tr A)=311) (u : C (tr A) fee≤17) : Limits A :=
  fun i => a i (fun _ j _ => le_trans (by decide : 8≤9) (rangeAll m u j).1)
#print axioms jointFee
#print axioms basicToLimits
end D310
