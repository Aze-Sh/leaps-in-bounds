import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy80 : Fast.TreeQ := .c [[45,60],[90,120,216],[105,353],[141,1161],[354,368],[417,1409,2433],[616,624],[1285],[2307]]
theorem simple80 : Fast.qOK 12 [] start80 (candidates 12 4 start80) 16 easy80 := by decide +kernel
theorem root80 : Route start80 three := easy (Fast.extendStep (by decide +kernel) simple80)
def easy81 : Fast.TreeQ := .c [[165],[2307,2433],[60,156],[153,393],[297,105],[204,78,108],[102,1124],[616,1632]]
theorem simple81 : Fast.qOK 12 [] start81 (candidates 12 4 start81) 16 easy81 := by decide +kernel
theorem root81 : Route start81 three := easy (Fast.extendStep (by decide +kernel) simple81)
def easy82 : Fast.TreeQ := .c [[78,326],[263,267,2307],[297,353,417],[338,354],[534,786],[778,1794],[785],[1286,1410],[1409,2433],[2322],[3078]]
theorem simple82 : Fast.qOK 12 [] start82 (candidates 12 4 start82) 16 easy82 := by decide +kernel
theorem root82 : Route start82 three := easy (Fast.extendStep (by decide +kernel) simple82)
def easy83 : Fast.TreeQ := .c [[45,60],[553,561,1569],[960],[1035,1037,1065,1545],[1073,1080],[1548,1576],[1570],[1601,1793],[2569],[3075,3105]]
theorem simple83 : Fast.qOK 12 [] start83 (candidates 12 4 start83) 16 easy83 := by decide +kernel
theorem root83 : Route start83 three := easy (Fast.extendStep (by decide +kernel) simple83)
#print axioms root83
end Uneven
