import AllRoots119
import AllClear119
import Only119
open Finset

theorem complete119 : G28.Clears 12 119 19 :=
  ⟨_,Mark28.everyProjection,Mark28.allListed Mark28.allClear119⟩

theorem contains_three_by_three_28_strong
    (M : Fin 28 → Fin 28 → Bool)
    (many : 311 ≤ (univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card) :
    ∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧ ∀ i ∈ R, ∀ j ∈ C, M i j=true :=
  D310.force119 complete119 M many

#check contains_three_by_three_28_strong
#print axioms complete119
#print axioms contains_three_by_three_28_strong
