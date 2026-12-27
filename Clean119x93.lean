import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy93 : Fast.TreeQ := .c [[83,593,1105],[2577,657],[643,649],[2185,1161],[1035,1097],[3137],[2055,2083,2307],[216,664,720],[1112,1560,1616],[1224,1672,1728]]
theorem simple93 : Fast.qOK 12 [] start93 (candidates 12 4 start93) 16 easy93 := by decide +kernel
theorem root93 : Route start93 three := easy (Fast.extendStep (by decide +kernel) simple93)
#print axioms root93
end Uneven
