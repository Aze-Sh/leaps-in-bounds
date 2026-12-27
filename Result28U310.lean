import Strong310
open Finset
theorem square28Upper310 :
    ∀ M : Fin 28 → Fin 28 → Bool,
      ¬ (∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧
        ∀ i ∈ R, ∀ j ∈ C, M i j=true) →
      (univ.filter (fun p : Fin 28 × Fin 28 => M p.1 p.2=true)).card ≤ 310 := by
  intro M avoid
  exact Nat.le_of_not_gt (fun h => avoid (contains_three_by_three_28_strong M h))
#check square28Upper310
#print axioms square28Upper310
