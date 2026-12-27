import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trNext8_0 : TreeQ := (.b 1413 (.w 11649936536080 11649936536080 0 9043225708576) (.b 1577 (.w 11146806724960 11146806724960 0 4641962263616) (.b 1606 (.w 11001080871250 11154954150025 0 5707080632352) .z)))
theorem checkNext8_0 : qOK 11 G28.level9 [1330,1240,906,849,692,364,227,31] (candidates 11 5 [1330,1240,906,849,692,364,227,31]) 1 trNext8_0 := by decide +kernel
def trNext8_1 : TreeQ := (.b 906 (.w 11146806724960 11146806724960 0 4638741039201) (.b 1413 (.w 9982902839170 3990653264020 0 209622992005) (.b 1606 (.w 9303992150320 3481478305120 0 1374564747460) .z)))
theorem checkNext8_1 : qOK 11 G28.level9 [1577,1330,1240,849,692,364,227,31] (candidates 11 5 [1577,1330,1240,849,692,364,227,31]) 1 trNext8_1 := by decide +kernel
def trNext8_2 : TreeQ := .z
theorem checkNext8_2 : qOK 11 G28.level9 [1578,1413,1240,849,692,364,227,31] (candidates 11 5 [1578,1413,1240,849,692,364,227,31]) 1 trNext8_2 := by decide +kernel
theorem routeNext8 : ∀ v ∈ G28.level8, Move 11 5 1 9 v G28.level9 := by
  intro v m
  simp only [G28.level8,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkNext8_0
  · exact extendStep (by decide +kernel) checkNext8_1
  · exact extendStep (by decide +kernel) checkNext8_2
#print axioms routeNext8
end Pass28
