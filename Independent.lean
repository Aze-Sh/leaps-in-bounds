import Audit29

open Finset

/-- A formulation in terms of arbitrary row and column sets and a count of ordered positions. -/
theorem contains_three_by_three
    (M : Fin 29 → Fin 29 → Bool)
    (many : 331 ≤ (univ.filter fun p : Fin 29 × Fin 29 => M p.1 p.2 = true).card) :
    ∃ R C : Finset (Fin 29), R.card = 3 ∧ C.card = 3 ∧
      ∀ i ∈ R, ∀ j ∈ C, M i j = true := by
  by_contra avoid
  have small := Z29Audit.upper M (by
    intro r c hr hc
    by_contra! all
    exact avoid ⟨univ.image r,univ.image c,by rw [card_image_of_injective _ hr];simp,
      by rw [card_image_of_injective _ hc];simp,by
        intro a ma b mb
        obtain ⟨i,_,rfl⟩ := mem_image.mp ma
        obtain ⟨j,_,rfl⟩ := mem_image.mp mb
        simpa using all i j⟩)
  have e (i : Fin 29) : ((List.finRange 29).filter (M i)).length =
      (univ.filter (fun j => M i j = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 29).filter (M i))]
    congr 1
    ext
    simp
  simp_rw [e] at small
  rw [← List.sum_toFinset _ (List.nodup_finRange 29),
    show (List.finRange 29).toFinset = univ by ext; simp] at small
  simp only [card_filter,Fintype.sum_prod_type] at many small
  exact Nat.not_succ_le_self 330 (many.trans small)

#check contains_three_by_three
#print axioms contains_three_by_three
