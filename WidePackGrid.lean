import WidePacking
open F5 (Bucket Bins)
open G30 (strip has3 conflicts)
namespace Wider
set_option maxHeartbeats 1500000
variable {α : Type}
theorem packL (L K : Bucket) :
  stack K.length L * unit K.length =
    pack (L.flatMap (fun x => K.map (fun y => (x,y)))) Prod.fst := by
  induction L with
  | nil => simp [stack,pack]
  | cons x l ih =>
    rw [List.flatMap_cons,packAppend,List.length_map,← ih]
    have e : pack (K.map (fun y => (x,y))) Prod.fst = unit K.length*x := by
      rw [← packUnit K x]
      simp [pack,List.map_map,Function.comp_def]
    rw [e,stack,Nat.shiftLeft_eq];ring

theorem packR (L K : Bucket) :
  stack K.length (List.replicate L.length (oneGrid K)) =
    pack (L.flatMap (fun x => K.map (fun y => (x,y)))) Prod.snd := by
  induction L with
  | nil => simp [stack,pack]
  | cons x l ih =>
    rw [List.flatMap_cons,packAppend,List.length_map,← ih,List.length_cons,List.replicate_succ,
      stack,Nat.shiftLeft_eq]
    simp [oneGrid,pack,List.map_map,Function.comp_def]

def board (L K : Bucket) := L.flatMap fun x => K.map (fun y => (x,y))
theorem boardMem {L K : Bucket} {x y : ℕ} : (x,y) ∈ board L K ↔ x ∈ L ∧ y ∈ K := by
  simp [board]
theorem dims (L K : Bucket) : (board L K).length=L.length*K.length := by
  induction L with
  | nil =>simp [board]
  | cons x xs ih =>
    unfold board at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem gridOk (L K : Bucket) (l : ∀ x ∈ L, x < b) (k : ∀ x ∈ K, x < b) :
  common L K = pack (board L K) (fun c => c.1 &&& c.2) := by
  unfold common
  dsimp only
  rw [packL,packR]
  apply packAnd
  · rintro ⟨x,y⟩ m
    exact (l _ (boardMem.mp m).1).trans (by decide : b < base)
  · rintro ⟨x,y⟩ m
    exact (k _ (boardMem.mp m).2).trans (by decide : b < base)

theorem andLow (x : ℕ) (l : x<b) (v : ℕ) :
    (x &&& v) = x &&& (v%b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,show b=2^29 by decide,Nat.testBit_mod_two_pow]
  by_cases h : i<29
  · simp [h]
  rw [Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (n:=2) (i:=29) (by decide) (by omega)))]
  simp
theorem rm (x : ℕ) (l : x<b) : x &&& (x+(b-1)) = strip x := by
  by_cases e : x=0
  · simp [e,strip]
  rw [andLow x l,show (x+(b-1))%b=x-1 by unfold b at *;omega]
  rfl
theorem valflag (x : ℕ) (l : x<b) : (x+(b-1)) &&& b = if 0 < x then b else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,show b=2^29 by decide,Nat.testBit_two_pow]
  by_cases h : 29=j
  · subst j
    by_cases h : 0<x
    · rw [if_pos h,Nat.testBit_two_pow,show x+(2^29-1)=2^29+(x-1) by omega,
        Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (show x-1<2^29 by unfold b at l;omega)]
      decide
    rw [if_neg h,Nat.testBit_lt_two_pow (show x+(2^29-1)<2^29 by omega)]
    simp
  rw [decide_eq_false h,Bool.and_false]
  split
  · rw [Nat.testBit_two_pow,decide_eq_false h]
  simp

theorem peeling {I : List α} {f : α → ℕ} (ok : ∀ i ∈ I, f i < b) :
    reduce (pack I f) (unit I.length*(b-1)) = pack I (fun i => strip (f i)) := by
  rw [reduce,← packUnit,packPlus]
  rw [packAnd (fun i mi => (ok i mi).trans (by decide : b<base))
    (fun i mi => show f i+(b-1)<base by have := ok i mi;unfold b base at *; omega)]
  exact packCongr (fun i mi => rm _ (ok i mi))

theorem flagOk {I : List α} {f : α → ℕ} (ok : ∀ i ∈ I, f i < b) :
   (pack I f + unit I.length*(b-1)) &&& (unit I.length*b) =
     pack I (fun i => if 0 < f i then b else 0) := by
  rw [← packUnit,← packUnit,packPlus]
  apply Eq.trans (packAnd ?_ ?_)
  · exact packCongr (fun i mi => valflag _ (ok i mi))
  · intro i mi
    have := ok i mi;unfold b base at *;omega
  · intro i _;decide
end Wider
