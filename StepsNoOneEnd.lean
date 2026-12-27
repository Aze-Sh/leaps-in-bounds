import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trNoOne_0 : TreeQ := .z
theorem checkNoOne_0 : qOK 11 [] [216,338,390,393,553,582,593,650,773,792,802,1062,1097,1108,1157,1170,1192,1539,1290,1548,1984,1329,692,364,227,31] (candidates 11 4 [216,338,390,393,553,582,593,650,773,792,802,1062,1097,1108,1157,1170,1192,1539,1290,1548,1984,1329,692,364,227,31]) 1 trNoOne_0 := by decide +kernel
def trNoOne_1 : TreeQ := .z
theorem checkNoOne_1 : qOK 11 [] [184,212,306,337,390,393,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31] (candidates 11 4 [184,212,306,337,390,393,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31]) 1 trNoOne_1 := by decide +kernel
def trNoOne_2 : TreeQ := .z
theorem checkNoOne_2 : qOK 11 [] [180,216,306,337,390,393,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31] (candidates 11 4 [180,216,306,337,390,393,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31]) 1 trNoOne_2 := by decide +kernel
def trNoOne_3 : TreeQ := .z
theorem checkNoOne_3 : qOK 11 [] [180,216,305,338,390,393,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31] (candidates 11 4 [180,216,305,338,390,393,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31]) 1 trNoOne_3 := by decide +kernel
def trNoOne_4 : TreeQ := .z
theorem checkNoOne_4 : qOK 11 [] [180,216,305,338,389,394,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31] (candidates 11 4 [180,216,305,338,389,394,658,550,553,581,586,792,960,1061,1066,1094,1300,1169,1440,1097,1795,1676,1648,364,227,31]) 1 trNoOne_4 := by decide +kernel
def trNoOne_5 : TreeQ := .z
theorem checkNoOne_5 : qOK 11 [] [184,212,305,338,390,393,658,550,553,581,586,788,960,1061,1066,1094,1304,1169,1440,1097,1795,1676,1648,364,227,31] (candidates 11 4 [184,212,305,338,390,393,658,550,553,581,586,788,960,1061,1066,1094,1304,1169,1440,1097,1795,1676,1648,364,227,31]) 1 trNoOne_5 := by decide +kernel
def trNoOne_6 : TreeQ := .z
theorem checkNoOne_6 : qOK 11 [] [180,216,306,337,389,394,658,550,553,581,586,788,960,1061,1066,1094,1304,1169,1440,1097,1795,1676,1648,364,227,31] (candidates 11 4 [180,216,306,337,389,394,658,550,553,581,586,788,960,1061,1066,1094,1304,1169,1440,1097,1795,1676,1648,364,227,31]) 1 trNoOne_6 := by decide +kernel
def trNoOne_7 : TreeQ := .z
theorem checkNoOne_7 : qOK 11 [] [108,180,216,306,337,390,424,554,582,585,657,960,1062,1065,1093,1170,1300,1539,792,1409,1676,1648,1354,805,227,31] (candidates 11 4 [108,180,216,306,337,390,424,554,582,585,657,960,1062,1065,1093,1170,1300,1539,792,1409,1676,1648,1354,805,227,31]) 1 trNoOne_7 := by decide +kernel
def trNoOne_8 : TreeQ := .z
theorem checkNoOne_8 : qOK 11 [] [108,180,216,306,337,424,452,554,582,585,657,898,1062,1065,1093,1170,1300,1539,792,1409,1676,1648,1354,805,227,31] (candidates 11 4 [108,180,216,306,337,424,452,554,582,585,657,898,1062,1065,1093,1170,1300,1539,792,1409,1676,1648,1354,805,227,31]) 1 trNoOne_8 := by decide +kernel
def trNoOne_9 : TreeQ := .z
theorem checkNoOne_9 : qOK 11 [] [108,180,216,306,337,390,393,554,582,585,657,792,960,1062,1065,1093,1170,1440,1539,1300,1676,1648,1354,805,227,31] (candidates 11 4 [108,180,216,306,337,390,393,554,582,585,657,792,960,1062,1065,1093,1170,1440,1539,1300,1676,1648,1354,805,227,31]) 1 trNoOne_9 := by decide +kernel
theorem routeNoOne : ∀ v ∈ G28.lines6, Move 11 4 1 21 v [] := by
  intro v m
  simp only [G28.lines6,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkNoOne_0
  · exact extendStep (by decide +kernel) checkNoOne_1
  · exact extendStep (by decide +kernel) checkNoOne_2
  · exact extendStep (by decide +kernel) checkNoOne_3
  · exact extendStep (by decide +kernel) checkNoOne_4
  · exact extendStep (by decide +kernel) checkNoOne_5
  · exact extendStep (by decide +kernel) checkNoOne_6
  · exact extendStep (by decide +kernel) checkNoOne_7
  · exact extendStep (by decide +kernel) checkNoOne_8
  · exact extendStep (by decide +kernel) checkNoOne_9
#print axioms routeNoOne
end Pass28
