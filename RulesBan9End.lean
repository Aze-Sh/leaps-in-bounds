import Inner27
namespace Rated
open F5 Fast Packed
set_option maxHeartbeats 150000000
set_option maxRecDepth 90000
def trBan9_0 : TreeQ := (.c [[553,1065,1545,1569,1576],[582,1094,1542,1602,1604],[1539],[1548],[1632]])
theorem checkBan9_0 : qOK 11 [] [1413,1330,1240,906,849,692,364,227,31] (candidates 11 4 [1413,1330,1240,906,849,692,364,227,31]) 13 trBan9_0 := by decide +kernel
theorem goBan9 : ∀ v ∈ G28.level9, Pass28.Move 11 4 13 13 v [] := by
  intro v m
  simp only [G28.level9,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Pass28.extendStep (by decide +kernel) checkBan9_0
#print axioms goBan9
end Rated
