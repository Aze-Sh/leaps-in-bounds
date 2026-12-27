import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trNext10_0 : TreeQ := (.b 1606 (.w 11649936536080 11649936536080 0 11584701642934304) .z)
theorem checkNext10_0 : qOK 11 G28.level11 [1577,1413,1330,1240,906,849,692,364,227,31] (candidates 11 5 [1577,1413,1330,1240,906,849,692,364,227,31]) 1 trNext10_0 := by decide +kernel
theorem routeNext10 : ∀ v ∈ G28.level10, Move 11 5 1 11 v G28.level11 := by
  intro v m
  simp only [G28.level10,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact extendStep (by decide +kernel) checkNext10_0
#print axioms routeNext10
end Pass28
