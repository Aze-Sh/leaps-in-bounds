import Inner27
namespace Rated
open F5 Fast Packed
set_option maxHeartbeats 150000000
set_option maxRecDepth 90000
def trSixBig_0 : TreeQ := .z
theorem checkSixBig_0 : qOK 12 G27.twelve [1084,496,716,1414,1123,795,2133,2218,2852,3400,3728] (candidates 12 4 [1084,496,716,1414,1123,795,2133,2218,2852,3400,3728]) 15 trSixBig_0 := by decide +kernel
def trSixBig_1 : TreeQ := .z
theorem checkSixBig_1 : qOK 12 G27.twelve [1084,496,710,1413,1123,795,2133,2218,2852,3400,3728] (candidates 12 4 [1084,496,710,1413,1123,795,2133,2218,2852,3400,3728]) 15 trSixBig_1 := by decide +kernel
def trSixBig_2 : TreeQ := .z
theorem checkSixBig_2 : qOK 12 G27.twelve [1084,496,716,1414,1633,795,2133,2218,2852,3400,3728] (candidates 12 4 [1084,496,716,1414,1633,795,2133,2218,2852,3400,3728]) 15 trSixBig_2 := by decide +kernel
def trSixBig_3 : TreeQ := .z
theorem checkSixBig_3 : qOK 12 G27.twelve [1084,496,716,1413,1633,795,2133,2218,2852,3400,3728] (candidates 12 4 [1084,496,716,1413,1633,795,2133,2218,2852,3400,3728]) 15 trSixBig_3 := by decide +kernel
def trSixBig_4 : TreeQ := (.b 3077 (.b 2577 (.b 2307 (.b 2185 (.b 2145 (.b 1545 (.b 1297 (.b 1185 (.b 1091 (.b 801 (.b 643 (.b 581 (.b 389 (.b 329 (.b 209 (.w 5712652036986 35545479026811 40 226271265206286181156896936019373116180) .z) .z) .z) .z) (.c [[209,705],[329],[389],[581]])) (.c [[209,705],[329,833],[389],[581],[643]])) (.c [[209,705],[329,833],[389],[581],[643],[801]])) (.c [[209,705],[329,833],[389],[581],[643],[801],[1091]])) (.c [[209,705],[329,833,1345],[389,1409],[581],[643],[801],[1091],[1185]])) (.c [[209,705],[329,833,1345],[389,1409],[581],[643,1665],[801],[1091],[1185],[1297]])) (.c [[209,705],[329,833,1345],[389,1409],[581],[643,1665],[801],[1091],[1185],[1297],[1545]])) (.c [[209,705,2241],[329,833,1345],[389,1409],[581],[643,1665],[801],[1091],[1185],[1297],[1545],[2145]])) (.c [[209,705,2241],[329,833,1345],[389,1409,2433],[581],[643,1665],[801],[1091],[1185],[1297],[1545],[2145],[2185]])) (.c [[209,705,2241],[329,833,1345],[389,1409,2433],[581],[643,1665],[801,2817],[1091],[1185],[1297],[1545],[2145],[2185],[2307]])) (.c [[209,705,2241],[329,833,1345],[389,1409,2433],[581],[643,1665],[801,2817],[1091,3137],[1185],[1297],[1545,3585],[2145],[2185],[2307],[2577]]))
theorem checkSixBig_4 : qOK 12 G27.twelve [1798,482,920,1228,1648,63,2388,2634,2724,3218,3368] (candidates 12 4 [1798,482,920,1228,1648,63,2388,2634,2724,3218,3368]) 15 trSixBig_4 := by decide +kernel
def trSixBig_5 : TreeQ := .z
theorem checkSixBig_5 : qOK 12 G27.twelve [1562,1129,2063,1420,118,963,2392,2728,3217,3362,3652] (candidates 12 4 [1562,1129,2063,1420,118,963,2392,2728,3217,3362,3652]) 15 trSixBig_5 := by decide +kernel
theorem goSixBig : ∀ v ∈ Fast.withTen, Pass28.Move 12 4 15 15 v G27.twelve := by
  intro v m
  simp only [Fast.withTen,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Pass28.extendStep (by decide +kernel) checkSixBig_0
  · exact Pass28.extendStep (by decide +kernel) checkSixBig_1
  · exact Pass28.extendStep (by decide +kernel) checkSixBig_2
  · exact Pass28.extendStep (by decide +kernel) checkSixBig_3
  · exact Pass28.extendStep (by decide +kernel) checkSixBig_4
  · exact Pass28.extendStep (by decide +kernel) checkSixBig_5
#print axioms goSixBig
end Rated
