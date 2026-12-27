import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trBan11_0 : TreeQ := .z
theorem checkBan11_0 : qOK 11 [] [1606,1577,1413,1330,1240,906,849,692,364,227,31] (candidates 11 4 [1606,1577,1413,1330,1240,906,849,692,364,227,31]) 10 trBan11_0 := by decide +kernel
theorem routeBan11 : ∀ v ∈ G28.level11, Move 11 4 10 10 v [] := by
  intro v m
  simp only [G28.level11,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact extendStep (by decide +kernel) checkBan11_0
#print axioms routeBan11
end Pass28
