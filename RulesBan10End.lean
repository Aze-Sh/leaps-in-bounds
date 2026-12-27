import Inner27
namespace Rated
open F5 Fast Packed
set_option maxHeartbeats 150000000
set_option maxRecDepth 90000
def trBan10_0 : TreeQ := .z
theorem checkBan10_0 : qOK 11 [] [1577,1413,1330,1240,906,849,692,364,227,31] (candidates 11 4 [1577,1413,1330,1240,906,849,692,364,227,31]) 11 trBan10_0 := by decide +kernel
theorem goBan10 : ∀ v ∈ G28.level10, Pass28.Move 11 4 11 11 v [] := by
  intro v m
  simp only [G28.level10,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Pass28.extendStep (by decide +kernel) checkBan10_0
#print axioms goBan10
end Rated
