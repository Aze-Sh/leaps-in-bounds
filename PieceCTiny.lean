import FamilyLists
namespace Fast
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 62000
def trC0 : TreeQ := .z
theorem checkC0 : qOK 12 fifteen [61,488,803,916,1202,1349,1610,2246,2330,2641,3209,3620] (candidates 12 4 [61,488,803,916,1202,1349,1610,2246,2330,2641,3209,3620]) 15 trC0 := by decide +kernel
#print axioms checkC0
def trC1 : TreeQ := .z
theorem checkC1 : qOK 12 fifteen [94,421,721,906,1256,1305,1574,2402,2601,2836,3141,3218] (candidates 12 4 [94,421,721,906,1256,1305,1574,2402,2601,2836,3141,3218]) 15 trC1 := by decide +kernel
#print axioms checkC1
def trC2 : TreeQ := .z
theorem checkC2 : qOK 12 fifteen [118,421,842,1166,1233,1577,1812,2280,2329,2629,2706,3362] (candidates 12 4 [118,421,842,1166,1233,1577,1812,2280,2329,2629,2706,3362]) 15 trC2 := by decide +kernel
#print axioms checkC2
def trC3 : TreeQ := .z
theorem checkC3 : qOK 12 fifteen [121,158,738,905,1315,1476,1588,2348,2629,2834,3146,3217] (candidates 12 4 [121,158,738,905,1315,1476,1588,2348,2629,2834,3146,3217]) 15 trC3 := by decide +kernel
#print axioms checkC3
def trC4 : TreeQ := .z
theorem checkC4 : qOK 12 fifteen [121,158,850,905,1315,1476,1588,2348,2629,2722,3146,3217] (candidates 12 4 [121,158,850,905,1315,1476,1588,2348,2629,2722,3146,3217]) 15 trC4 := by decide +kernel
#print axioms checkC4
def trC5 : TreeQ := .z
theorem checkC5 : qOK 12 fifteen [188,738,782,913,1075,1353,1620,2245,2386,2601,3210,3364] (candidates 12 4 [188,738,782,913,1075,1353,1620,2245,2386,2601,3210,3364]) 15 trC5 := by decide +kernel
#print axioms checkC5
def trC6 : TreeQ := .z
theorem checkC6 : qOK 12 fifteen [206,241,868,1301,1322,1618,1673,2377,2450,2588,2595,3236] (candidates 12 4 [206,241,868,1301,1322,1618,1673,2377,2450,2588,2595,3236]) 15 trC6 := by decide +kernel
#print axioms checkC6
def trC7 : TreeQ := .z
theorem checkC7 : qOK 12 fifteen [217,362,436,1543,1592,1984,2642,2721,2828,3172,3210,3345] (candidates 12 4 [217,362,436,1543,1592,1984,2642,2721,2828,3172,3210,3345]) 15 trC7 := by decide +kernel
#print axioms checkC7
def trC8 : TreeQ := .z
theorem checkC8 : qOK 12 fifteen [217,362,436,1549,1648,1922,2582,2728,2881,3107,3268,3352] (candidates 12 4 [217,362,436,1549,1648,1922,2582,2728,2881,3107,3268,3352]) 15 trC8 := by decide +kernel
#print axioms checkC8
end Fast
