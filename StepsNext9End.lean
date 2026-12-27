import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trNext9_0 : TreeQ := (.b 1577 (.w 11649936536080 11649936536080 0 325702574508064) (.b 1606 (.w 11645894266930 11645894266930 0 324636382399520) .z))
theorem checkNext9_0 : qOK 11 G28.level10 [1413,1330,1240,906,849,692,364,227,31] (candidates 11 5 [1413,1330,1240,906,849,692,364,227,31]) 1 trNext9_0 := by decide +kernel
theorem routeNext9 : ∀ v ∈ G28.level9, Move 11 5 1 10 v G28.level10 := by
  intro v m
  simp only [G28.level9,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact extendStep (by decide +kernel) checkNext9_0
#print axioms routeNext9
end Pass28
