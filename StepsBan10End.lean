import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trBan10_0 : TreeQ := .z
theorem checkBan10_0 : qOK 11 [] [1577,1413,1330,1240,906,849,692,364,227,31] (candidates 11 4 [1577,1413,1330,1240,906,849,692,364,227,31]) 12 trBan10_0 := by decide +kernel
theorem routeBan10 : ∀ v ∈ G28.level10, Move 11 4 12 12 v [] := by
  intro v m
  simp only [G28.level10,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact extendStep (by decide +kernel) checkBan10_0
#print axioms routeBan10
end Pass28
