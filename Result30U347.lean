import Strong347
open Finset
theorem square30Upper347 :
    ∀ M : Fin 30 → Fin 30 → Bool,
      ¬ (∃ R C : Finset (Fin 30), R.card=3 ∧ C.card=3 ∧
        ∀ i ∈ R, ∀ j ∈ C, M i j=true) →
      (univ.filter (fun p : Fin 30 × Fin 30 => M p.1 p.2=true)).card ≤ 347 := by
  intro M avoid
  exact Nat.le_of_not_gt (fun h => avoid (contains_three_by_three_30_strong M h))
#check square30Upper347
#print axioms square30Upper347
