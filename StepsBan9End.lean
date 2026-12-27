import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trBan9_0 : TreeQ := .z
theorem checkBan9_0 : qOK 11 [] [1413,1330,1240,906,849,692,364,227,31] (candidates 11 4 [1413,1330,1240,906,849,692,364,227,31]) 14 trBan9_0 := by decide +kernel
theorem routeBan9 : ∀ v ∈ G28.level9, Move 11 4 14 14 v [] := by
  intro v m
  simp only [G28.level9,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact extendStep (by decide +kernel) checkBan9_0
#print axioms routeBan9
end Pass28
