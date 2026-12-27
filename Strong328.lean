import CoverAll29
import Exceptional329
import AllOrdinary329
open Finset
set_option maxRecDepth 160000
set_option maxHeartbeats 160000000
theorem contains_three_by_three_29_strong
    (M : Fin 29 → Fin 29 → Bool)
    (many : 329 ≤ (univ.filter fun p : Fin 29 × Fin 29 => M p.1 p.2=true).card) :
    ∃ R C : Finset (Fin 29), R.card=3 ∧ C.card=3 ∧ ∀ i ∈ R, ∀ j ∈ C, M i j=true :=
  Finite329.reduced Cov29.fourDone Finite329.allOrdinary Finite329.exceptional M many
#check contains_three_by_three_29_strong
#print axioms contains_three_by_three_29_strong
