import Inner27
namespace Rated
open F5 Fast Packed
set_option maxHeartbeats 150000000
set_option maxRecDepth 90000
def trBan11_0 : TreeQ := .z
theorem checkBan11_0 : qOK 11 [] [1606,1577,1413,1330,1240,906,849,692,364,227,31] (candidates 11 4 [1606,1577,1413,1330,1240,906,849,692,364,227,31]) 9 trBan11_0 := by decide +kernel
theorem goBan11 : ∀ v ∈ G28.level11, Pass28.Move 11 4 9 9 v [] := by
  intro v m
  simp only [G28.level11,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Pass28.extendStep (by decide +kernel) checkBan11_0
#print axioms goBan11
end Rated
