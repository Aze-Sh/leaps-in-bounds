import Strong328
open Finset
theorem square29Upper328 :
    ∀ M : Fin 29 → Fin 29 → Bool,
      ¬ (∃ R C : Finset (Fin 29), R.card=3 ∧ C.card=3 ∧
        ∀ i ∈ R, ∀ j ∈ C, M i j=true) →
      (univ.filter (fun p : Fin 29 × Fin 29 => M p.1 p.2=true)).card ≤ 328 := by
  intro M avoid
  exact Nat.le_of_not_gt (fun h => avoid (contains_three_by_three_29_strong M h))
#check square29Upper328
#print axioms square29Upper328
