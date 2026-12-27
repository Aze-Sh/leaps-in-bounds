import CoverLogic29
import P29tiny0
import P29tiny1
import P29tiny2
import P29tiny3
import P29tiny4
import P29tiny5
import P29tiny6
import P29tiny7
import P29tiny8
import P29tiny9
import P29tiny10
import P29tiny11
import P29tiny12
import P29tiny13
import P29finalA0
import P29finalA1
import P29finalA2
import P29finalA3
import P29finalA4
import P29finalA5
import P29finalA6
import P29finalA7
import P29finalA8
import P29finalA9
import P29finalA10
import P29finalA11
import P29finalA12
import P29finalA14
namespace Cov29
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
theorem fourDone : CompletedFour fullDB := by
  intro s ms
  simp only [F5.lev11_4,List.mem_cons,List.not_mem_nil,or_false] at ms
  rcases ms with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solveA0
  · exact solveA1
  · exact solveA2
  · exact solveA3
  · exact solveA4
  · exact solveA5
  · exact solveA6
  · exact solveA7
  · exact solveA8
  · exact solveA9
  · exact solveA10
  · exact solveA11
  · exact solveA12
  · exact solveA13
  · exact solveA14
#print axioms fourDone
end Cov29
