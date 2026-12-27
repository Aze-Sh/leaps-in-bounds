import WideGrid
open Finset
namespace Wider
set_option maxHeartbeats 1600000
theorem step {x : ℕ} (p : x < base) (X i : ℕ) :
    (x + X*base).testBit i = if i<30 then x.testBit i else X.testBit (i-30) := by
  have eq : (x+X*base)/base=X ∧ (x+X*base)%base=x :=
    (Nat.div_mod_unique (by decide : 0<base)).mpr ⟨by rw [Nat.mul_comm base],p⟩
  split
  next h =>
    have e := Nat.testBit_mod_two_pow (x+X*base) 30 i
    rw [show (2:ℕ)^30=base by decide, eq.2,decide_eq_true h,Bool.true_and] at e
    exact e.symm
  next h =>
    have e := Nat.testBit_shiftRight (i:=30) (j:=i-30) (x+X*base)
    rw [Nat.shiftRight_eq_div_pow,show (2:ℕ)^30=base by decide,eq.1,show 30+(i-30)=i by omega] at e
    exact e.symm

theorem andStep {x y : ℕ} (p : x<base) (q : y<base) (X Y : ℕ) :
    ((x+X*base) &&& (y+Y*base)) = (x &&& y)+(X &&& Y)*base := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,step p,step q,step (Nat.and_le_left.trans_lt p)]
  split <;> simp [Nat.testBit_and]
theorem orStep {x y : ℕ} (p : x<base) (q : y<base) (X Y : ℕ) :
    ((x+X*base) ||| (y+Y*base)) = (x ||| y)+(X ||| Y)*base := by
  have h : x ||| y < base := Nat.or_lt_two_pow (n:=30) p q
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,step p,step q,step h]
  split <;> simp [Nat.testBit_or]

def pack {α : Type} (I : List α) (f : α → ℕ) := stack 1 (I.map f)
variable {α : Type} {I : List α} {f g : α → ℕ}
theorem packCons (x : α) (L : List α) (f : α → ℕ) :
    pack (x::L) f = f x+pack L f*base := by
  simp only [pack,List.map_cons,stack,Nat.shiftLeft_eq]
  rfl
theorem packAnd (a : ∀ i ∈ I, f i<base) (b : ∀ i ∈ I, g i<base) :
    (pack I f &&& pack I g) = pack I (fun i => f i &&& g i) := by
  induction I with
  | nil => simp [pack,stack]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at a b
    rw [packCons,packCons,packCons,andStep a.1 b.1,ih a.2 b.2]
theorem packOr (a : ∀ i ∈ I, f i<base) (b : ∀ i ∈ I, g i<base) :
    (pack I f ||| pack I g) = pack I (fun i => f i ||| g i) := by
  induction I with
  | nil => simp [pack,stack]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at a b
    rw [packCons,packCons,packCons,orStep a.1 b.1,ih a.2 b.2]
theorem packPlus (L : List α) (f g : α → ℕ) :
    pack L f + pack L g = pack L (fun i => f i + g i) := by
  induction L with
  | nil => simp [pack,stack]
  | cons x xs ih => rw [packCons,packCons,packCons,← ih]; ring
theorem packCongr (e : ∀ i ∈ I, f i = g i) : pack I f=pack I g := by
  unfold pack;rw [List.map_congr_left e]
theorem unpack {f g : α → ℕ} (p : ∀ i ∈ I, f i<base) (q : ∀ i ∈ I, g i<base)
    (eq : pack I f=pack I g) (i) (mi : i ∈ I) : f i=g i := by
  induction I with
  | nil => simp at mi
  | cons x xs ih =>
    rw [packCons,packCons] at eq
    simp only [List.forall_mem_cons] at p q
    have h := p.1
    have k := q.1
    unfold base at eq h k
    rcases List.mem_cons.mp mi with rfl|m
    · omega
    exact ih p.2 q.2 (by omega) m

theorem unitEq (n : ℕ) : (base-1)*unit n+1 = 2^(30*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have t : 2^(30*(n+1)) = (base-1)*(1+unit n*base)+1 := by
      rw [Nat.mul_succ,pow_add,← ih,show (2:ℕ)^30=base by decide]
      unfold base
      norm_num
      ring
    conv => lhs; arg 1; arg 2; unfold unit;rw [Nat.one_shiftLeft,t]
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (show 0<base-1 by decide), t]
theorem unitSucc (n : ℕ) : unit (n+1)=1+unit n*base := by
  have h := unitEq (n+1)
  rw [Nat.mul_succ,pow_add,← unitEq n,show (2:ℕ)^30=base by decide] at h
  unfold base at *
  omega
theorem packUnit (I : List α) (x : ℕ) : pack I (fun _ => x)=unit I.length*x := by
  induction I with
  | nil => simp [unit,pack,stack]
  | cons y ys ih => rw [packCons,ih,List.length_cons,unitSucc];ring
theorem packAppend (L K : List α) (f : α → ℕ) :
    pack (L++K) f=pack L f+pack K f*2^(30*L.length) := by
  induction L with
  | nil => simp [pack,stack]
  | cons x xs ih =>
    rw [List.cons_append,packCons,packCons,ih,List.length_cons,Nat.mul_succ,pow_add,show (2:ℕ)^30=base by decide]
    ring
end Wider
