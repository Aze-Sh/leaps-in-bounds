import TwoLow
import All308
import AllEleven119
import Triples119
import RulesTwelveEnd
import RouteA
import Three119x0
import Three119x1
import Three119x2
open Finset
set_option maxRecDepth 86000
set_option maxHeartbeats 30000000
namespace Uneven
theorem inner : Steps := ⟨Fast.routeA,extendEleven,Rated.goTwelve,extendTriple⟩
theorem outer : External := by
  intro s m
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact settled0
  · exact settled1
  · exact settled2
end Uneven

theorem exact28_one_unit_of_deficit :
    IsGreatest {t : ℕ | ∃ M : Fin 28 → Fin 28 → Bool,
      (¬∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧ ∀ i ∈ R, ∀ j ∈ C, M i j=true) ∧
      (∑ i, (11-(univ.filter fun j => M i j=true).card))≤1 ∧
      (univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card=t} 308 :=
    Uneven.maximum Limit28.yes Uneven.inner Uneven.outer

theorem two_units_in_each_part
    (M : Fin 28 → Fin 28 → Bool)
    (f : ¬∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧ ∀ i ∈ R, ∀ j ∈ C, M i j=true)
    (m : 309≤(univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card) :
    2≤(∑ i, (11-(univ.filter fun j => M i j=true).card)) ∧
    2≤(∑ j, (11-(univ.filter fun i => M i j=true).card)) :=
  Uneven.allSides Limit28.yes Uneven.inner Uneven.outer M f m

theorem neighborhood_deficit_28
    (M : Fin 28 → Fin 28 → Bool)
    (f : ¬∃ R C : Finset (Fin 28), R.card=3 ∧ C.card=3 ∧ ∀ i ∈ R, ∀ j ∈ C, M i j=true)
    (m : 309≤(univ.filter fun p : Fin 28 × Fin 28 => M p.1 p.2=true).card)
    (i : Fin 28) (high : 12≤(univ.filter fun j => M i j=true).card) :
    2≤(∑ j ∈ univ with M i j=true, (11-(univ.filter fun a => M a j=true).card)) := by
  have h : 309 ≤ Z.total M := by rw [← Limit28.size]; exact m
  exact Uneven.twice Limit28.yes Uneven.inner Uneven.outer (Limit28.toFree M f) h i high
#check exact28_one_unit_of_deficit
#print axioms exact28_one_unit_of_deficit
#check two_units_in_each_part
#print axioms two_units_in_each_part
#check neighborhood_deficit_28
#print axioms neighborhood_deficit_28
