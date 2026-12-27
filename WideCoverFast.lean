import Transport30
open Finset
namespace Wider
open F5 (Bucket Bins tab tabOk pop poisons countEq)
open G30 (mask popMask)
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
def block (m hi : ℕ) := tab m 22 (3 - pop ((m >>> 22) &&& hi) 7)
def bitmap (T : Bucket) (hi : ℕ) : ℕ :=
  T.foldr (fun m v => block m hi ||| v) 0
def entries (Y : Bucket) (hi : ℕ) : ℕ :=
  Y.foldr (fun y a => if y >>> 22 == hi then (1 <<< (y &&& 4194303)) ||| a else a) 0
def screen (D : Bucket) (G : Bucket) (hi : ℕ) : Bool :=
  let P := tab 4194303 22 (12 - pop hi 7)
  let C := bitmap (poisons D) hi ||| entries G hi
  P &&& C == P
def rowSet (D : Bucket) (G : Bucket) (i n : ℕ) := (List.range n).all fun j => screen D G (i+j)
theorem splitTest {D : Bucket} {G : Bucket} {i a b : ℕ}
    (l : rowSet D G i a) (r : rowSet D G (i+a) b) : rowSet D G i (a+b) := by
  simp only [rowSet,List.all_eq_true,List.mem_range] at *
  intro j mj
  by_cases h : j<a
  · exact l j h
  have z := r (j-a) (by omega)
  rwa [show i+a+(j-a)=i+j by omega] at z
theorem cutPop (x : ℕ) :
    pop x 29 = pop (x % 4194304) 22 + pop (x >>> 22) 7 := by
  rw [countEq,show (29:ℕ)=22+7 by decide,sum_range_add,countEq,countEq]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i mi
    have e := mem_range.mp mi
    rw [show (4194304:ℕ)=2^22 by decide,Nat.testBit_mod_two_pow]
    simp [e]
  · apply sum_congr rfl
    intro i mi
    rw [Nat.testBit_shiftRight]

theorem bitError (m x : ℕ) (h : (block m (x >>> 22)).testBit (x%4194304)) :
    3 ≤ (mask (x &&& m)).card := by
  rw [block,tabOk] at h
  rw [← popMask,cutPop]
  have e : (x &&& m) >>> 22 = m >>> 22 &&& x >>> 22 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_shiftRight,Nat.testBit_and,Bool.and_comm]
  have v : pop ((x &&& m) % 4194304) 22 = pop ((x % 4194304) &&& m) 22 := by
    have t : (x &&& m) % 4194304 = (x % 4194304) &&& m := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [show (4194304:ℕ)=2^22 by decide]
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Bool.and_assoc]
    rw [t]
  rw [e,v]
  omega

theorem poisonError (T : Bucket) (x : ℕ) (h : (bitmap T (x >>> 22)).testBit (x%4194304)) :
    ∃ m ∈ T, 3 ≤ (mask (x &&& m)).card := by
  induction T with
  | nil => simp [bitmap] at h
  | cons m t ih =>
    change (block m (x >>> 22) ||| bitmap t (x >>> 22)).testBit _ = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨m,by simp,bitError _ _ a⟩
    obtain ⟨v,mv,c⟩ := ih b
    exact ⟨v,by simp [mv],c⟩

theorem isMember (Y : Bucket) (x : ℕ) (h : (entries Y (x >>> 22)).testBit (x%4194304)) :
    x ∈ Y := by
  induction Y with
  | nil => simp [entries] at h
  | cons y ys ih =>
    change (if y >>> 22 == x >>> 22 then (1 <<< (y &&& 4194303)) ||| entries ys (x >>> 22)
      else entries ys (x >>> 22)).testBit (x%4194304) = true at h
    rw [List.mem_cons]
    split at h
    next a =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      rcases h with e|e
      · have h1 := Nat.and_two_pow_sub_one_eq_mod y 22
        norm_num at h1
        simp only [beq_iff_eq,Nat.shiftRight_eq_div_pow] at a
        norm_num at a
        left; omega
      exact Or.inr (ih e)
    next => exact Or.inr (ih h)

def Exhausts (D : Bucket) (G : Bucket) : Prop :=
  ∀ x : ℕ, x < 2^29 → 12 ≤ (mask x).card →
    (∀ a ∈ D, ∀ b ∈ D, a < b → (mask (x &&& (a &&& b))).card ≤ 2) →
    x ∈ G

theorem rowSound {D : Bucket} {G : Bucket} (all : rowSet D G 0 128) :
    Exhausts D G := by
  intro x l q okay
  have hx : x >>> 22 < 128 := by
    rw [Nat.shiftRight_eq_div_pow];norm_num at l ⊢;omega
  have h := List.all_eq_true.mp all (x >>> 22) (List.mem_range.mpr hx)
  simp only [Nat.zero_add,screen,beq_iff_eq] at h
  have yes : (tab 4194303 22 (12-pop (x >>> 22) 7)).testBit (x%4194304) = true := by
    rw [tabOk,show (4194303:ℕ)=2^22-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    norm_num
    rw [← popMask,cutPop] at q
    omega
  have m := congrArg (fun v : ℕ => v.testBit (x%4194304)) h
  simp only [Nat.testBit_and,yes,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at m
  rcases m with bad|b
  · obtain ⟨z,mz,t⟩ := poisonError (poisons D) x bad
    obtain ⟨a,ma,r⟩ := List.mem_flatMap.mp mz
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp r
    obtain ⟨ub,lt⟩ := List.mem_filter.mp mu
    subst z
    have := okay a ma u ub (of_decide_eq_true lt)
    omega
  exact isMember G x b
end Wider
