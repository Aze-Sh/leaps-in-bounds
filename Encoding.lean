import Frame
open Finset
namespace Z
abbrev V := Fin 11
def bits (x i : ℕ) : Bool := decide (x / 2^i % 2 = 1)
def D (x : ℕ) : Finset V := univ.filter fun i => bits x i.val
def digits (x : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => digits x k + x / 2^k % 2
def pc (x : ℕ) := digits x 11
theorem pcD (x : ℕ) : (D x).card = pc x := by
  have ff (n) : (∑ i ∈ range n, x / 2^i % 2) = digits x n := by
    induction n <;> simp [*,digits,sum_range_succ]
  unfold D pc
  rw [card_filter,← ff,Finset.sum_range]
  apply sum_congr rfl
  intro i _
  simp [bits]
  split <;> omega

theorem packBits (d : ℕ) (p : ℕ → Bool) : ∃ m < 2^d, ∀ i < d, m.testBit i = p i := by
  induction d generalizing p with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ d ih =>
    obtain ⟨m,l,t⟩ := ih (fun i => p (i+1))
    refine ⟨2*m + (p 0).toNat,by rw [pow_succ]; cases p 0 <;> simp <;> omega,?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases p 0 <;> simp [Nat.add_mod,Nat.mul_mod]
    | succ i =>
      rw [Nat.testBit_succ, show (2*m+(p 0).toNat)/2 = m by cases p 0 <;> simp <;> omega]
      exact t i (by omega)
theorem encode (S : Finset V) : ∃ m < 2048, D m = S := by
  obtain ⟨m,l,h⟩ := packBits 11 (fun i => decide ((⟨i%11,by omega⟩ : V) ∈ S))
  refine ⟨m,l,?_⟩
  ext i
  have e : (⟨i.val%11,by omega⟩ : V) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have a := h i i.isLt
  rw [e,Nat.testBit_eq_decide_div_mod_eq] at a
  simp only [D,mem_filter,mem_univ,true_and,bits,a]
  simp
def ok (x y : ℕ) := decide (pc (x &&& y) ≤ 2)
theorem okD (x y : ℕ) : ok x y = true ↔ (D x ∩ D y).card ≤ 2 := by
  have e : D x ∩ D y = D (x &&& y) := by
    ext i
    simp [D,bits,← Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_and]
  simp [e,pcD,ok]
def pool (k : ℕ) := (List.range 2048).filter fun x => pc x == k
def cand (k : ℕ) (s : List ℕ) := (pool k).filter fun x => s.all (ok x)
def πm (p : ℕ) (i : V) : V := ⟨(p / 16^i.val % 16) % 11,by omega⟩
def vs := List.finRange 11
def invTest (p q : ℕ) := vs.all fun i => πm q (πm p i) == i
theorem permInj {p q : ℕ} (h : invTest p q) : Function.Injective (πm p) := by
  apply Function.LeftInverse.injective (g:=πm q)
  exact fun i => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
def chk (p y x : ℕ) := vs.all fun i => bits y i.val == bits x (πm p i).val
theorem renameD {p q x y : ℕ} (h : invTest p q) (r : chk p y x) :
    (D y).image (πm p) = D x := by
  have onto := Finite.surjective_of_injective (permInj h)
  ext j
  obtain ⟨i,rfl⟩ := onto j
  have hh : πm p i ∈ image (πm p) (D y) ↔ i ∈ D y := by
    simp [mem_image,(permInj h).eq_iff]
  rw [hh]
  have e := beq_iff_eq.mp (List.all_eq_true.mp r i (List.mem_finRange i))
  simp [D,e]
end Z
