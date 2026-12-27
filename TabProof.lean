import Tab5
open Finset Z R2
namespace F5
theorem lowBit (m n : ℕ) : ((m >>> n) &&& 1) = (if m.testBit n then 1 else 0) := by
  have eq := Nat.and_two_pow_sub_one_eq_mod (m >>> n) 1
  rw [show (2:ℕ)^1-1=1 by decide, pow_one, Nat.shiftRight_eq_div_pow] at eq
  rw [Nat.shiftRight_eq_div_pow,eq,Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all <;> omega

theorem countEq (x n : ℕ) : pop x n = ∑ j ∈ range n, if x.testBit j then 1 else 0 := by
  induction n with
  | zero => simp [pop]
  | succ n ih => rw [pop,lowBit,ih,sum_range_succ]
theorem popMask (x : ℕ) : pop x 28 = (mask x).card := by
  rw [countEq,mask,card_filter]
theorem lowEq {x y m n : ℕ} (eq : ∀ j < n, x.testBit j = y.testBit j) :
    pop (x &&& m) n = pop (y &&& m) n := by
  rw [countEq,countEq]
  apply sum_congr rfl
  intro j mj
  rw [Nat.testBit_and,Nat.testBit_and,eq _ (mem_range.mp mj)]

theorem tabOk (m n r x : ℕ) : (tab m n r).testBit x = true ↔ x < 2^n ∧ r ≤ pop (x &&& m) n := by
  induction n generalizing r x with
  | zero =>
    rw [tab,pop,pow_zero]
    by_cases e : r=0
    · subst r
      rw [if_pos rfl,show (1:ℕ)=2^(0:ℕ) by decide,Nat.testBit_two_pow,decide_eq_true_eq]
      omega
    simp [e]
  | succ n ih =>
    cases r with
    | zero =>
      simp only [tab,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      simp
    | succ r =>
      simp only [tab,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
         Bool.and_eq_true,decide_eq_true_eq,ih,lowBit,pop,Nat.testBit_and]
      by_cases e : x < 2^n
      · rw [Nat.testBit_lt_two_pow e]
        simp [e,show ¬ x ≥ 2^n by omega]
        rw [pow_succ]
        omega
      · have el : 2^n ≤ x := by omega
        have q : pop (x &&& m) n = pop ((x-2^n) &&& m) n := by
          apply lowEq
          intro j hj
          exact (show x = 2^n+(x-2^n) by omega) ▸ (by
            rw [Nat.add_sub_cancel_left,Nat.testBit_two_pow_add_gt hj])
        by_cases u : x-2^n < 2^n
        · have xx : x.testBit n = true := by
            have tt := Nat.testBit_two_pow_add_eq (x-2^n) n
            rw [Nat.add_sub_of_le el,Nat.testBit_lt_two_pow u] at tt
            exact tt
          rw [q,xx,pow_succ]
          cases mm : m.testBit n <;> simp [ih,e,el,u] <;> omega
        · rw [pow_succ]
          cases mm : m.testBit n <;> simp [ih,e,el,u] <;> omega
end F5
