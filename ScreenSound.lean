import TabProof
open Finset Z R2
namespace F5
set_option maxHeartbeats 1500000

theorem cutPop (x : ℕ) :
    pop x 28 = pop (x % 131072) 17 + pop (x >>> 17) 11 := by
  rw [countEq,show (28:ℕ)=17+11 by decide,sum_range_add,countEq,countEq]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i mi
    have e := mem_range.mp mi
    rw [show (131072:ℕ)=2^17 by decide,Nat.testBit_mod_two_pow]
    simp [e]
  · apply sum_congr rfl
    intro i mi
    rw [Nat.testBit_shiftRight]

theorem bitError (m x : ℕ) (h : (block m (x >>> 17)).testBit (x%131072)) :
    3 ≤ (mask (x &&& m)).card := by
  rw [block,tabOk] at h
  rw [← popMask,cutPop]
  have e : (x &&& m) >>> 17 = m >>> 17 &&& x >>> 17 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_shiftRight,Nat.testBit_and,Bool.and_comm]
  have v : pop ((x &&& m) % 131072) 17 = pop ((x % 131072) &&& m) 17 := by
    have t : (x &&& m) % 131072 = (x % 131072) &&& m := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [show (131072:ℕ)=2^17 by decide]
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Bool.and_assoc]
    rw [t]
  rw [e,v]
  omega

theorem poisonError (T : Bucket) (x : ℕ) (h : (bitmap T (x >>> 17)).testBit (x%131072)) :
    ∃ m ∈ T, 3 ≤ (mask (x &&& m)).card := by
  induction T with
  | nil => simp [bitmap] at h
  | cons m t ih =>
    change (block m (x >>> 17) ||| bitmap t (x >>> 17)).testBit _ = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨m,by simp,bitError _ _ a⟩
    obtain ⟨v,mv,c⟩ := ih b
    exact ⟨v,by simp [mv],c⟩

theorem isMember (Y : Bucket) (x : ℕ) (h : (entries Y (x >>> 17)).testBit (x%131072)) :
    x ∈ Y := by
  induction Y with
  | nil => simp [entries] at h
  | cons y ys ih =>
    change (if y >>> 17 == x >>> 17 then (1 <<< (y &&& 131071)) ||| entries ys (x >>> 17)
      else entries ys (x >>> 17)).testBit (x%131072) = true at h
    rw [List.mem_cons]
    split at h
    next a =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      rcases h with e|e
      · have h1 := Nat.and_two_pow_sub_one_eq_mod y 17
        norm_num at h1
        simp only [beq_iff_eq,Nat.shiftRight_eq_div_pow] at a
        norm_num at a
        left; omega
      exact Or.inr (ih e)
    next => exact Or.inr (ih h)

def Sized (G : Bins) := G.flatten.all fun y => decide (pop y 28 ≤ 12)
def Exhausts (D : Bucket) (G : Bins) : Prop :=
  ∀ x : ℕ, x < 2^28 → 12 ≤ (mask x).card →
    (∀ a ∈ D, ∀ b ∈ D, a < b → (mask (x &&& (a &&& b))).card ≤ 2) →
    (mask x).card ≤ 12 ∧ ∃ L ∈ G, x ∈ L

theorem rowSound {D : Bucket} {G : Bins} (all : rowSet D G 0 2048) (sz : Sized G) :
    Exhausts D G := by
  intro x l q okay
  have hx : x >>> 17 < 2048 := by
    rw [Nat.shiftRight_eq_div_pow];norm_num at l ⊢;omega
  have h := List.all_eq_true.mp all (x >>> 17) (List.mem_range.mpr hx)
  simp only [Nat.zero_add,screen,beq_iff_eq] at h
  have yes : (tab 131071 17 (12-pop (x >>> 17) 11)).testBit (x%131072) = true := by
    rw [tabOk,show (131071:ℕ)=2^17-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    norm_num
    rw [← popMask,cutPop] at q
    omega
  have m := congrArg (fun v : ℕ => v.testBit (x%131072)) h
  simp only [Nat.testBit_and,yes,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at m
  rcases m with bad|b
  · obtain ⟨z,mz,t⟩ := poisonError (poisons D) x bad
    obtain ⟨a,ma,r⟩ := List.mem_flatMap.mp mz
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp r
    obtain ⟨ub,lt⟩ := List.mem_filter.mp mu
    subst z
    have := okay a ma u ub (of_decide_eq_true lt)
    omega
  have m := isMember G.flatten x b
  refine ⟨?_,List.mem_flatten.mp m⟩
  rw [← popMask]
  exact of_decide_eq_true (List.all_eq_true.mp sz x m)

end F5
