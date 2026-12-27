import StepsNext6Sec0
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trNext6_29 : TreeQ := .z
theorem checkNext6_29 : qOK 11 G28.level7 [1798,1648,913,364,227,31] (candidates 11 5 [1798,1648,913,364,227,31]) 1 trNext6_29 := by decide +kernel
def trNext6_30 : TreeQ := .z
theorem checkNext6_30 : qOK 11 G28.level7 [1795,1676,1648,364,227,31] (candidates 11 5 [1795,1676,1648,364,227,31]) 1 trNext6_30 := by decide +kernel
def trNext6_31 : TreeQ := (.b 440 (.w 11639915574595 11631713126245 12 206703650) (.b 468 (.w 11627835966070 11631047443045 12 174197825) (.b 914 (.w 11421694247305 11000643552805 12 140674115) (.b 1425 (.w 10249454436490 692690577490 12 107119684) .z))))
theorem checkNext6_31 : qOK 11 G28.level7 [1676,1648,1354,805,227,31] (candidates 11 5 [1676,1648,1354,805,227,31]) 1 trNext6_31 := by decide +kernel
theorem routeNext6 : ∀ v ∈ G28.level6, Move 11 5 1 7 v G28.level7 := by
  intro v m
  simp only [G28.level6,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkNext6_0
  · exact extendStep (by decide +kernel) checkNext6_1
  · exact extendStep (by decide +kernel) checkNext6_2
  · exact extendStep (by decide +kernel) checkNext6_3
  · exact extendStep (by decide +kernel) checkNext6_4
  · exact extendStep (by decide +kernel) checkNext6_5
  · exact extendStep (by decide +kernel) checkNext6_6
  · exact extendStep (by decide +kernel) checkNext6_7
  · exact extendStep (by decide +kernel) checkNext6_8
  · exact extendStep (by decide +kernel) checkNext6_9
  · exact extendStep (by decide +kernel) checkNext6_10
  · exact extendStep (by decide +kernel) checkNext6_11
  · exact extendStep (by decide +kernel) checkNext6_12
  · exact extendStep (by decide +kernel) checkNext6_13
  · exact extendStep (by decide +kernel) checkNext6_14
  · exact extendStep (by decide +kernel) checkNext6_15
  · exact extendStep (by decide +kernel) checkNext6_16
  · exact extendStep (by decide +kernel) checkNext6_17
  · exact extendStep (by decide +kernel) checkNext6_18
  · exact extendStep (by decide +kernel) checkNext6_19
  · exact extendStep (by decide +kernel) checkNext6_20
  · exact extendStep (by decide +kernel) checkNext6_21
  · exact extendStep (by decide +kernel) checkNext6_22
  · exact extendStep (by decide +kernel) checkNext6_23
  · exact extendStep (by decide +kernel) checkNext6_24
  · exact extendStep (by decide +kernel) checkNext6_25
  · exact extendStep (by decide +kernel) checkNext6_26
  · exact extendStep (by decide +kernel) checkNext6_27
  · exact extendStep (by decide +kernel) checkNext6_28
  · exact extendStep (by decide +kernel) checkNext6_29
  · exact extendStep (by decide +kernel) checkNext6_30
  · exact extendStep (by decide +kernel) checkNext6_31
#print axioms routeNext6
end Pass28
