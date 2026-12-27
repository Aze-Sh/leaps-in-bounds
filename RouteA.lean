import StudyCore
import FamilyLists
import PieceA0Root
import PieceA1Root
import PieceA2Root
open F5
namespace Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000
theorem routeA : ∀ v ∈ stars12, Move 5 6 11 v eleven := by
  intro v m
  simp only [stars12,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkA0
  · exact extendStep (by decide +kernel) checkA1
  · exact extendStep (by decide +kernel) checkA2
#print axioms routeA
end Fast
