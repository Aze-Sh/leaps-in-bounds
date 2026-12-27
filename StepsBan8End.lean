import Terms28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def trBan8_0 : TreeQ := (.c [[389,1157,1285,1409,1412],[553,1065,1545,1569,1576],[582,1094,1542,1602,1604],[1061,1093,1541],[1158],[1289],[1539,1665],[1548,1796],[1632]])
theorem checkBan8_0 : qOK 11 [] [1330,1240,906,849,692,364,227,31] (candidates 11 4 [1330,1240,906,849,692,364,227,31]) 16 trBan8_0 := by decide +kernel
def trBan8_1 : TreeQ := (.c [[389,390,1412],[393,394,904],[582,586,1602],[650,778,898],[774,1542,1796],[1093,1094,1604],[1157,1158],[1285,1409],[1666,1920]])
theorem checkBan8_1 : qOK 11 [] [1577,1330,1240,849,692,364,227,31] (candidates 11 4 [1577,1330,1240,849,692,364,227,31]) 16 trBan8_1 := by decide +kernel
def trBan8_2 : TreeQ := .z
theorem checkBan8_2 : qOK 11 [] [1578,1413,1240,849,692,364,227,31] (candidates 11 4 [1578,1413,1240,849,692,364,227,31]) 16 trBan8_2 := by decide +kernel
theorem routeBan8 : ∀ v ∈ G28.level8, Move 11 4 16 16 v [] := by
  intro v m
  simp only [G28.level8,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact extendStep (by decide +kernel) checkBan8_0
  · exact extendStep (by decide +kernel) checkBan8_1
  · exact extendStep (by decide +kernel) checkBan8_2
#print axioms routeBan8
end Pass28
