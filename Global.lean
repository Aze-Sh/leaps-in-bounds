import Frame
open Finset
namespace Z
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool
def row (A : Mat n) (i : Fin n) := univ.filter (A i · = true)
def tr (A : Mat n) : Mat n := fun i j => A j i
def total (A : Mat n) := weight univ (row A)
def Free (A : Mat n) :=
  ∀ r c : Fin 3 → Fin n, Function.Injective r → Function.Injective c →
    ∃ i j, A (r i) (c j) = false

theorem trFree {A : Mat n} (h : Free A) : Free (tr A) := by
  intro r c a b
  obtain ⟨i,j,hij⟩ := h c r b a
  exact ⟨j,i,hij⟩

theorem trTotal (A : Mat n) : total (tr A) = total A := by
  unfold total weight row tr
  simp only [card_filter]
  rw [sum_comm]

theorem packRow (A : Mat n) (h : Free A) (r : Fin n) :
    Pack (row A r) (univ.erase r) (fun j => row A r ∩ row A j) := by
  refine ⟨fun _ _ => inter_subset_left, ?_⟩
  intro i hi j hj ij
  by_contra! hb
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hb
  let f := (Fintype.equivFinOfCardEq (show Fintype.card t = 3 by simpa)).symm
  let R : Fin 3 → Fin n := ![r,i,j]
  have inj : Function.Injective R := by
    have ir := (mem_erase.mp hi).1
    have jr := (mem_erase.mp hj).1
    intro a b e
    have aux (c : Fin 3) : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases aux a with rfl|rfl|rfl <;> rcases aux b with rfl|rfl|rfl <;> simp [R,ir,jr,ij,Ne.symm ir,Ne.symm jr,Ne.symm ij] at e ⊢
  obtain ⟨a,b,ba⟩ := h R (fun x => (f x).val) inj (fun _ _ e => f.injective (Subtype.ext e))
  have hx := ht (f b).property
  simp only [mem_inter,row,mem_filter,mem_univ,true_and] at hx
  have aux : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases aux with rfl|rfl|rfl <;> simp [R,hx.1.1,hx.1.2,hx.2.2] at ba

def cost (A : Mat n) (r : Fin n) :=
  weight (univ.erase r) (fun j => row A r ∩ row A j)

theorem costSum (A : Mat n) :
    ∑ r, cost A r = ∑ c, (row (tr A) c).card * ((row (tr A) c).card-1) := by
  have eq (r : Fin n) : cost A r =
      ∑ c, if A r c = true then (row (tr A) c).card-1 else 0 := by
    unfold cost weight
    simp only [show ∀ i j, row A i ∩ row A j =
        univ.filter (fun c => A i c = true ∧ A j c = true) from
        fun i j => by ext; simp [row],card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    by_cases hc : A r c = true
    · simp only [hc,true_and,if_true]
      rw [← card_filter, filter_erase]
      exact card_erase_of_mem (s:=row (tr A) c) (by simp [row,tr,hc] : r ∈ row (tr A) c)
    · simp [hc]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

def Bound (n a b d : ℕ) := ∀ (X I : Finset (Fin n)) (B : Fin n → Finset (Fin n)),
  Pack X I B → I.card = n-1 →
    a * X.card + d * weight I B ≤ d * (X.card*(X.card-1)) + b

theorem side {A : Mat n} (h : Free A) {a b d : ℕ} (bound : Bound n a b d) :
    a * total A + d * ∑ r, cost A r ≤ d * ∑ c, cost (tr A) c + n*b := by
  rw [costSum (tr A)]
  unfold total weight
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  have ne : (∑ _ : Fin n, b) = n*b := by simp
  rw [← ne,← sum_add_distrib]
  exact sum_le_sum fun r _ => bound _ _ _ (packRow A h r) (by simp)

theorem finalBound {A : Mat n} (h : Free A) {a b d : ℕ} (bound : Bound n a b d) :
    a * total A ≤ n*b := by
  have ha := side h bound
  have hb := side (trFree h) bound
  rw [trTotal] at hb
  change _ ≤ d * ∑ r, cost A r + n*b at hb
  omega
end Z
