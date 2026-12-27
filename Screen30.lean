import Data30
open Finset Z R2
namespace G30
open F5 (tab tabOk pop countEq Bucket Bins poisons)
set_option maxHeartbeats 1500000

theorem cutPop (x : ℕ) :
    pop x 29 = pop (x % 524288) 19 + pop (x >>> 19) 10 := by
  rw [countEq,show (29:ℕ)=19+10 by decide,sum_range_add,countEq,countEq]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i mi
    have e := mem_range.mp mi
    rw [show (524288:ℕ)=2^19 by decide,Nat.testBit_mod_two_pow]
    simp [e]
  · apply sum_congr rfl
    intro i mi
    rw [Nat.testBit_shiftRight]

theorem bitIff (m x r : ℕ) : (test m (x >>> 19) r).testBit (x%524288) = true ↔
    r ≤ (mask (x &&& m)).card := by
  rw [test,tabOk]
  rw [← popMask,cutPop]
  have e : (x &&& m) >>> 19 = m >>> 19 &&& x >>> 19 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_shiftRight,Nat.testBit_and,Bool.and_comm]
  have v : pop ((x &&& m) % 524288) 19 = pop ((x % 524288) &&& m) 19 := by
    have t : (x &&& m) % 524288 = (x % 524288) &&& m := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [show (524288:ℕ)=2^19 by decide]
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Bool.and_assoc]
    rw [t]
  rw [e,v]
  omega

theorem poisonError (T : Bucket) (x : ℕ) (h : (rejectRows T (x >>> 19)).testBit (x%524288)) :
    ∃ m ∈ T, 3 ≤ (mask (x &&& m)).card := by
  induction T with
  | nil => simp [rejectRows] at h
  | cons m t ih =>
    change (test m (x >>> 19) 3 ||| rejectRows t (x >>> 19)).testBit _ = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨m,by simp,(bitIff _ _ 3).mp a⟩
    obtain ⟨v,mv,c⟩ := ih b
    exact ⟨v,by simp [mv],c⟩

theorem isMember (Y : Bucket) (x : ℕ) (h : (entries Y (x >>> 19)).testBit (x%524288)) :
    x ∈ Y := by
  induction Y with
  | nil => simp [entries] at h
  | cons y ys ih =>
    change (if y >>> 19 == x >>> 19 then (1 <<< (y &&& 524287)) ||| entries ys (x >>> 19)
      else entries ys (x >>> 19)).testBit (x%524288) = true at h
    rw [List.mem_cons]
    split at h
    next a =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      rcases h with e|e
      · have h1 := Nat.and_two_pow_sub_one_eq_mod y 19
        norm_num at h1
        simp only [beq_iff_eq,Nat.shiftRight_eq_div_pow] at a
        norm_num at a
        left; omega
      exact Or.inr (ih e)
    next => exact Or.inr (ih h)


theorem wrongFree (E : Bucket) (x : ℕ)
    (a : ∀ m ∈ E, 4 ≤ (mask (x &&& m)).card ∧ (mask (x &&& m)).card ≤ 5) :
    (wrong E (x >>> 19)).testBit (x%524288) = false := by
  induction E with
  | nil => simp [wrong]
  | cons m t ih =>
    have b := a m (by simp)
    have q := (bitIff m x 4).mpr b.1
    have l := show (test m (x >>> 19) 6).testBit (x%524288) = false by
      apply Bool.eq_false_iff.mpr;intro t;have := (bitIff _ _ _).mp t;omega
    have z := ih (fun k mk => a k (by simp [mk]))
    change ((test m (x >>> 19) 6 ||| (test m (x >>> 19) 4 ^^^ ((1 <<< 524288)-1))) |||
      wrong t (x >>> 19)).testBit (x%524288) = false
    simp only [Nat.testBit_or,Nat.testBit_xor,l,q,z,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    simp [show x%524288 < 524288 by omega]

def Exhausts (D E Y : Bucket) : Prop :=
  ∀ x : ℕ, x < 2^29 → 12 ≤ (mask x).card →
    (∀ a ∈ D, ∀ b ∈ D, a < b → (mask (x &&& (a &&& b))).card ≤ 2) →
    (E ≠ [] → (mask x).card ≤ 13) →
    (∀ m ∈ E, 4 ≤ (mask (x &&& m)).card ∧ (mask (x &&& m)).card ≤ 5) →
    x ∈ Y

theorem highOk (x r : ℕ) :
    (tab 524287 19 (r-pop (x >>> 19) 10)).testBit (x%524288) = true ↔ r ≤ (mask x).card := by
  rw [tabOk,show (524287:ℕ)=2^19-1 by decide,Nat.and_two_pow_sub_one_eq_mod,← popMask,cutPop]
  norm_num
  omega

theorem rowSound {D E Y : Bucket} (all : rowSet D E Y 0 1024) : Exhausts D E Y := by
  intro x l q okay ub cond
  have hx : x >>> 19 < 1024 := by
    rw [Nat.shiftRight_eq_div_pow];norm_num at l ⊢;omega
  have h := List.all_eq_true.mp all (x >>> 19) (List.mem_range.mpr hx)
  simp only [Nat.zero_add,screen,beq_iff_eq] at h
  have yes := (highOk x 12).mpr q
  have m := congrArg (fun v : ℕ => v.testBit (x%524288)) h
  have no : (if E.isEmpty then 0 else tab 524287 19 (14-pop (x >>> 19) 10)).testBit
      (x%524288) = false := by
    split
    · simp
    next q =>
      apply Bool.eq_false_iff.mpr
      intro t
      have tt := (highOk x 14).mp t
      have := ub (by intro e; simp [e] at q)
      omega
  simp only [Nat.testBit_and,yes,Bool.true_and,Nat.testBit_or,no,Bool.false_or,
    wrongFree E x cond,Bool.or_false,Bool.or_eq_true] at m
  rcases m with bad|b
  · obtain ⟨z,mz,t⟩ := poisonError (poisons D) x bad
    obtain ⟨a,ma,r⟩ := List.mem_flatMap.mp mz
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp r
    obtain ⟨ub,lt⟩ := List.mem_filter.mp mu
    subst z
    have := okay a ma u ub (of_decide_eq_true lt)
    omega
  exact isMember Y x b
end G30
