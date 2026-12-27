import Sharp27
open Finset
theorem square27Upper293 :
    ∀ M : Fin 27 → Fin 27 → Bool,
      ¬ (∃ R C : Finset (Fin 27), R.card=3 ∧ C.card=3 ∧
        ∀ i ∈ R, ∀ j ∈ C, M i j=true) →
      (univ.filter (fun p : Fin 27 × Fin 27 => M p.1 p.2=true)).card ≤ 293 := by
  intro M avoid
  exact Nat.le_of_not_gt (fun h => avoid (contains_three_by_three_27 M h))
#check square27Upper293
#print axioms square27Upper293
