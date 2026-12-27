import StudyCore
import FamilyLists
import PieceD0
import PieceD1
import PieceD10
import PieceD11
import PieceD12
import PieceD13
import PieceD14
import PieceD15
import PieceD2
import PieceD3
import PieceD4
import PieceD5
import PieceD6
import PieceD7
import PieceD8
import PieceD9
open F5
namespace Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000
theorem routeD : ∀ v ∈ fifteen, Move 3 1 1 v endList := by
  intro v m
  simp only [fifteen,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkD0
  · exact extendStep (by decide +kernel) checkD1
  · exact extendStep (by decide +kernel) checkD2
  · exact extendStep (by decide +kernel) checkD3
  · exact extendStep (by decide +kernel) checkD4
  · exact extendStep (by decide +kernel) checkD5
  · exact extendStep (by decide +kernel) checkD6
  · exact extendStep (by decide +kernel) checkD7
  · exact extendStep (by decide +kernel) checkD8
  · exact extendStep (by decide +kernel) checkD9
  · exact extendStep (by decide +kernel) checkD10
  · exact extendStep (by decide +kernel) checkD11
  · exact extendStep (by decide +kernel) checkD12
  · exact extendStep (by decide +kernel) checkD13
  · exact extendStep (by decide +kernel) checkD14
  · exact extendStep (by decide +kernel) checkD15
#print axioms routeD
end Fast
