import Local309
open Finset Z R2
namespace Limit28
open G28 (Mat28 Pt Clears)
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000

def Safe (A : Mat28) := ¬∃ R C : Finset Pt, R.card=3 ∧ C.card=3 ∧
    ∀ i ∈ R, ∀ j ∈ C, A i j=true
def amount (A : Mat28) := (univ.filter fun p : Pt × Pt => A p.1 p.2=true).card

theorem toFree (A : Mat28) (h : Safe A) : Free A := by
  intro r c ri ci
  by_contra! all
  apply h
  refine ⟨univ.image r,univ.image c,?_,?_,?_⟩
  · rw [card_image_of_injective _ ri];simp
  · rw [card_image_of_injective _ ci];simp
  intro a ma b mb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ma
  obtain ⟨y,_,rfl⟩ := mem_image.mp mb
  simpa using all x y

theorem size (A : Mat28) : amount A=total A := by
  unfold amount total weight row
  simp only [card_filter,Fintype.sum_prod_type]

/-- Circulant construction of daniel-munro, published in Leaps in Bounds
    on 8 December 2026 as zarankiewicz-28-3-lower-308. Bit zero is column zero. -/
def masks : List ℕ := [72484407,144968814,21502173,43004346,86008692,172017384,75599313,151198626,33961797,67923594,135847188,3258921,6517842,13035684,26071368,52142736,104285472,208570944,148706433,28977411,57954822,115909644,231819288,195203121,121970787,243941574,219447693,170459931]
def word (i : ℕ) : ℕ := masks.getD i 0
def example28 (i j : Pt) : Bool := (word i).testBit j

theorem degreeExample (i : Pt) : d example28 i=11 := by
  have h : (List.range 28).all (fun j => F5.pop (word j) 28 == 11) := by decide +kernel
  change (F5.decode 28 (word i)).card=11
  rw [F5.decSize]
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr i.isLt))

def verifyRow (i : ℕ) := (List.range 28).all (fun j =>
    (List.range 28).all (fun k => i == j || i == k || j == k ||
      decide (F5.pop (word i &&& word j &&& word k) 28 ≤ 2)))

theorem checked : (List.range 28).all verifyRow := by
  apply List.all_eq_true.mpr
  intro j mj
  have := List.mem_range.mp mj
  interval_cases j <;> decide +kernel

theorem safeExample : Safe example28 := by
  rintro ⟨R,C,h,c,v⟩
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp h
  have a := List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)
  have b := List.all_eq_true.mp a j.val (List.mem_range.mpr j.isLt)
  have z := List.all_eq_true.mp b k.val (List.mem_range.mpr k.isLt)
  have sm : F5.pop (word i &&& word j &&& word k) 28 ≤ 2 := by
    simpa [Fin.val_inj,ij,ik,jk] using z
  have ss : C ⊆ F5.decode 28 (word i &&& word j &&& word k) := by
    intro x mx
    have xi : (word i).testBit x := v i (by simp) x mx
    have xj : (word j).testBit x := v j (by simp) x mx
    have xk : (word k).testBit x := v k (by simp) x mx
    simp [F5.decode,Nat.testBit_and,xi,xj,xk]
  have s := card_le_card ss
  rw [F5.decSize,c] at s
  omega

theorem admissible : Safe example28 ∧ (∀ i,11≤d example28 i) ∧ amount example28=308 := by
  refine ⟨safeExample,fun i => (degreeExample i).ge,?_⟩
  rw [size]
  change (∑ i,d example28 i)=308
  simp [degreeExample]
#print axioms admissible
end Limit28
