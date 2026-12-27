import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trNext7_0 : TreeQ := (.b 1330 (.w 11649936536080 11649936536080 0 247132686368) (.b 1413 (.w 11649077961985 11649077961985 0 213846658080) (.b 1577 (.w 11585260306945 11585260306945 0 247100148768) (.b 1606 (.w 11584401732880 11584401732880 0 213814183968) .z))))
theorem checkNext7_0 : qOK 11 G28.level8 [1240,906,849,692,364,227,31] (candidates 11 5 [1240,906,849,692,364,227,31]) 1 trNext7_0 := by decide +kernel
def trNext7_1 : TreeQ := (.b 906 (.w 11649936536080 11649936536080 0 247132684353) (.b 1413 (.w 10619128652545 10619128652545 0 247130521731) (.b 1577 (.w 11649936536080 11649936536080 1 247132686368) (.b 1606 (.w 10619128652545 10619128652545 1 247130525792) .z))))
theorem checkNext7_1 : qOK 11 G28.level8 [1330,1240,849,692,364,227,31] (candidates 11 5 [1330,1240,849,692,364,227,31]) 1 trNext7_1 := by decide +kernel
def trNext7_2 : TreeQ := (.b 1578 (.w 11649936536080 11649936536080 2 247132686368) (.b 1802 (.w 9986976547495 1799700828820 2 36682534016) (.b 1826 (.w 11078638536340 11078638536340 2 107548476480) (.b 906 (.w 11649077961985 11649077961985 0 213846592577) (.b 1330 (.w 10619128652545 10619128652545 0 247130489987) (.b 1577 (.w 1736612805160 2818412401060 0 39795658951) (.b 1606 (.w 10489776194320 9523644539920 1 247033008131) .z)))))))
theorem checkNext7_2 : qOK 11 G28.level8 [1413,1240,849,692,364,227,31] (candidates 11 5 [1413,1240,849,692,364,227,31]) 1 trNext7_2 := by decide +kernel
def trNext7_3 : TreeQ := (.b 1577 (.w 11584401732880 11584401732880 2 213814183937) (.b 1578 (.w 10489776194305 9523644539905 2 247033008131) .z))
theorem checkNext7_3 : qOK 11 G28.level8 [1414,1240,849,692,364,227,31] (candidates 11 5 [1414,1240,849,692,364,227,31]) 1 trNext7_3 := by decide +kernel
def trNext7_4 : TreeQ := (.b 1577 (.w 11094791853190 11207723611540 2 108589678657) .z)
theorem checkNext7_4 : qOK 11 G28.level8 [1798,1240,849,692,364,227,31] (candidates 11 5 [1798,1240,849,692,364,227,31]) 1 trNext7_4 := by decide +kernel
def trNext7_5 : TreeQ := (.b 1413 (.w 9986976547495 1799700828820 2 2322795649) .z)
theorem checkNext7_5 : qOK 11 G28.level8 [1802,1240,849,692,364,227,31] (candidates 11 5 [1802,1240,849,692,364,227,31]) 1 trNext7_5 := by decide +kernel
def trNext7_6 : TreeQ := (.b 1240 (.w 10489776194305 9523644539905 2 246965932067) .z)
theorem checkNext7_6 : qOK 11 G28.level8 [1578,1414,849,692,364,227,31] (candidates 11 5 [1578,1414,849,692,364,227,31]) 1 trNext7_6 := by decide +kernel
def trNext7_7 : TreeQ := .z
theorem checkNext7_7 : qOK 11 G28.level8 [1610,1414,849,692,364,227,31] (candidates 11 5 [1610,1414,849,692,364,227,31]) 1 trNext7_7 := by decide +kernel
def trNext7_8 : TreeQ := .z
theorem checkNext7_8 : qOK 11 G28.level8 [1736,1414,849,692,364,227,31] (candidates 11 5 [1736,1414,849,692,364,227,31]) 1 trNext7_8 := by decide +kernel
def trNext7_9 : TreeQ := .z
theorem checkNext7_9 : qOK 11 G28.level8 [1984,1578,1329,692,364,227,31] (candidates 11 5 [1984,1578,1329,692,364,227,31]) 1 trNext7_9 := by decide +kernel
def trNext7_10 : TreeQ := .z
theorem checkNext7_10 : qOK 11 G28.level8 [1928,1606,1329,692,364,227,31] (candidates 11 5 [1928,1606,1329,692,364,227,31]) 1 trNext7_10 := by decide +kernel
def trNext7_11 : TreeQ := .z
theorem checkNext7_11 : qOK 11 G28.level8 [1928,1618,1329,692,364,227,31] (candidates 11 5 [1928,1618,1329,692,364,227,31]) 1 trNext7_11 := by decide +kernel
def trNext7_12 : TreeQ := .z
theorem checkNext7_12 : qOK 11 G28.level8 [1798,1673,1361,692,364,227,31] (candidates 11 5 [1798,1673,1361,692,364,227,31]) 1 trNext7_12 := by decide +kernel
def trNext7_13 : TreeQ := .z
theorem checkNext7_13 : qOK 11 G28.level8 [1826,1673,1361,692,364,227,31] (candidates 11 5 [1826,1673,1361,692,364,227,31]) 1 trNext7_13 := by decide +kernel
def trNext7_14 : TreeQ := .z
theorem checkNext7_14 : qOK 11 G28.level8 [1826,1624,1425,692,364,227,31] (candidates 11 5 [1826,1624,1425,692,364,227,31]) 1 trNext7_14 := by decide +kernel
theorem routeNext7 : ∀ v ∈ G28.level7, Move 11 5 1 8 v G28.level8 := by
  intro v m
  simp only [G28.level7,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkNext7_0
  · exact extendStep (by decide +kernel) checkNext7_1
  · exact extendStep (by decide +kernel) checkNext7_2
  · exact extendStep (by decide +kernel) checkNext7_3
  · exact extendStep (by decide +kernel) checkNext7_4
  · exact extendStep (by decide +kernel) checkNext7_5
  · exact extendStep (by decide +kernel) checkNext7_6
  · exact extendStep (by decide +kernel) checkNext7_7
  · exact extendStep (by decide +kernel) checkNext7_8
  · exact extendStep (by decide +kernel) checkNext7_9
  · exact extendStep (by decide +kernel) checkNext7_10
  · exact extendStep (by decide +kernel) checkNext7_11
  · exact extendStep (by decide +kernel) checkNext7_12
  · exact extendStep (by decide +kernel) checkNext7_13
  · exact extendStep (by decide +kernel) checkNext7_14
#print axioms routeNext7
end Pass28
