import StudyCore
import FamilyLists
import PieceC10Root
import PieceC9
import PieceCTiny
open F5
namespace Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000
theorem routeC : ∀ v ∈ base12, Move 4 15 15 v fifteen := by
  intro v m
  simp only [base12,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkC0
  · exact extendStep (by decide +kernel) checkC1
  · exact extendStep (by decide +kernel) checkC2
  · exact extendStep (by decide +kernel) checkC3
  · exact extendStep (by decide +kernel) checkC4
  · exact extendStep (by decide +kernel) checkC5
  · exact extendStep (by decide +kernel) checkC6
  · exact extendStep (by decide +kernel) checkC7
  · exact extendStep (by decide +kernel) checkC8
  · exact extendStep (by decide +kernel) checkC9
  · exact extendStep (by decide +kernel) checkC10
#print axioms routeC
end Fast
