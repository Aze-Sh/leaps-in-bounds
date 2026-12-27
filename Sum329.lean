import EndCases
open Finset Z R2
namespace Sharp
set_option maxHeartbeats 2600000
def No123 : Prop := ∀ (A : M), Free A → total A=330 → ∀ (i : V), d A i=12 → cost A i=123 → False

theorem localRule (base : Quick.Avoid 11 3 F5.h0) (other : No123)
    (A : M) (f : Free A) (mass : total A=330) (i : V) :
    2*cost A i + 32*d A i + send A i ≤ 2*(d A i*(d A i-1)) + 364 + recv A i := by
  have h := packRow A f i
  have ic : (univ.erase i).card=28 := by simp
  by_cases lo : d A i ≤ 9
  · have v := smallK h lo
    rw [ic] at v
    change 3*cost A i ≤ (d A i).choose 3 + 28*8 at v
    have e : send A i=d A i*(10-d A i) := by
      unfold send
      simp only [coin,if_pos lo,sum_const,smul_eq_mul]
      rfl
    rw [e]
    generalize d A i=k at lo v ⊢
    interval_cases k <;> norm_num [Nat.choose] at v ⊢ <;> omega
  by_cases ten : d A i=10
  · have t := sentTen A f i ten
    rw [ten];omega
  have e : send A i=0 := by simp [send,coin,lo,ten]
  rw [e,add_zero]
  have u := nonneg A (by decide) (by decide) f i
  unfold bill money b at u
  by_cases el : d A i=11
  · rw [el] at u ⊢
    by_cases eq : cost A i=117
    · have := critical11 base A f mass i el eq
      omega
    omega
  by_cases tw : d A i=12
  · have a : cost A i ≠ 124 := avoid124 A f mass i tw
    have b : cost A i ≠ 123 := other A f mass i tw
    rw [tw] at u ⊢
    omega
  by_cases th : d A i=13
  · rw [th]
    by_cases gt : 131 ≤ cost A i
    · have := getThirteen A f i th gt
      omega
    omega
  by_cases fo : d A i=14
  · have q : cost A i≤140 := cap14 h fo ic
    rw [fo];omega
  have hi : 15 ≤ d A i := by omega
  have z := grow h (u:=131) (show 13 ≤ d A i by omega) (fun _ _ hh xl => cap13 hh xl ic)
  change cost A i ≤ 131 + (d A i-13)*(131/13) at z
  have lm : d A i ≤ 29 := (card_le_univ _).trans (by simp)
  generalize d A i=k at hi lm z ⊢
  interval_cases k <;> norm_num at z ⊢ <;> omega

theorem folded (base : Quick.Avoid 11 3 F5.h0) (other : No123)
    (A : M) (f : Free A) (mass : total A=330) :
    2*(∑ i,cost A i)+32*330+(∑ i,send A i) ≤
    2*(∑ j,cost (tr A) j)+29*364+(∑ j,send (tr A) j) := by
  have t := sum_le_sum (s:=univ) (fun i _ => localRule base other A f mass i)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,conserve] at t
  rw [costSum (tr A),← mass]
  exact t

theorem combine (base : Quick.Avoid 11 3 F5.h0) (other : No123) : ¬ ZGoal 29 3 330 := by
  intro ex
  obtain ⟨A,f,m⟩ := exactWeight 29 330 ex
  have s := folded base other A f m
  have t := folded base other (tr A) (trFree f) ((trTotal A).trans m)
  rw [show tr (tr A)=A from rfl] at t
  omega
#print axioms combine
end Sharp
