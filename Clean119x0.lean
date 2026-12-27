import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy0 : Fast.TreeQ := .c [[1050],[1297],[1440,1248],[1161,201,1217],[1218,1220],[1601,1632],[225,228,736]]
theorem simple0 : Fast.qOK 12 [] start0 (candidates 12 4 start0) 16 easy0 := by decide +kernel
theorem root0 : Route start0 three := easy (Fast.extendStep (by decide +kernel) simple0)
def easy1 : Fast.TreeQ := .c [[75],[594,610,1602,2626],[1106,1218],[1161,1217],[1297],[1412],[1546],[1601,1632]]
theorem simple1 : Fast.qOK 12 [] start1 (candidates 12 4 start1) 16 easy1 := by decide +kernel
theorem root1 : Route start1 three := easy (Fast.extendStep (by decide +kernel) simple1)
def easy2 : Fast.TreeQ := .c [[27,75],[78,198,326,582],[210,338],[297,305],[354],[708],[1297],[1602,2626],[2322],[3075]]
theorem simple2 : Fast.qOK 12 [] start2 (candidates 12 4 start2) 16 easy2 := by decide +kernel
theorem root2 : Route start2 three := easy (Fast.extendStep (by decide +kernel) simple2)
def easy3 : Fast.TreeQ := .c [[99,1091,1121],[282,284],[1218],[1297,1313],[1601,1632],[2322],[3075,3105]]
theorem simple3 : Fast.qOK 12 [] start3 (candidates 12 4 start3) 16 easy3 := by decide +kernel
theorem root3 : Route start3 three := easy (Fast.extendStep (by decide +kernel) simple3)
def easy4 : Fast.TreeQ := .c [[210,216,240,464],[228,452,480],[338,354],[404],[848],[1218],[1440],[2322],[2569],[3075]]
theorem simple4 : Fast.qOK 12 [] start4 (candidates 12 4 start4) 16 easy4 := by decide +kernel
theorem root4 : Route start4 three := easy (Fast.extendStep (by decide +kernel) simple4)
def easy5 : Fast.TreeQ := .c [[27,57,281,537],[282,284,792],[297],[568],[1218],[1297],[2322],[2569],[3075]]
theorem simple5 : Fast.qOK 12 [] start5 (candidates 12 4 start5) 16 easy5 := by decide +kernel
theorem root5 : Route start5 three := easy (Fast.extendStep (by decide +kernel) simple5)
def easy6 : Fast.TreeQ := .c [[2322],[2569],[3075],[108,228],[270,326],[354,480],[1440],[240,464],[404,452],[708,198],[1218]]
theorem simple6 : Fast.qOK 12 [] start6 (candidates 12 4 start6) 16 easy6 := by decide +kernel
theorem root6 : Route start6 three := easy (Fast.extendStep (by decide +kernel) simple6)
def easy7 : Fast.TreeQ := .c [[57,281,297],[108],[198,326],[270,284],[708],[1218],[1297],[2322],[2569],[3075]]
theorem simple7 : Fast.qOK 12 [] start7 (candidates 12 4 start7) 16 easy7 := by decide +kernel
theorem root7 : Route start7 three := easy (Fast.extendStep (by decide +kernel) simple7)
def easy8 : Fast.TreeQ := .c [[210,338],[2322],[354,368],[848],[1297,1285],[1541,1037],[1035,3075]]
theorem simple8 : Fast.qOK 12 [] start8 (candidates 12 4 start8) 16 easy8 := by decide +kernel
theorem root8 : Route start8 three := easy (Fast.extendStep (by decide +kernel) simple8)
def easy9 : Fast.TreeQ := .c [[2322],[3075],[108,204],[354,326],[270,396],[156,404],[464,452],[1412],[198,708]]
theorem simple9 : Fast.qOK 12 [] start9 (candidates 12 4 start9) 16 easy9 := by decide +kernel
theorem root9 : Route start9 three := easy (Fast.extendStep (by decide +kernel) simple9)
def easy10 : Fast.TreeQ := .c [[57,297,305],[108],[198,326],[354,368],[561],[708],[1297],[2322],[3075]]
theorem simple10 : Fast.qOK 12 [] start10 (candidates 12 4 start10) 16 easy10 := by decide +kernel
theorem root10 : Route start10 three := easy (Fast.extendStep (by decide +kernel) simple10)
def easy11 : Fast.TreeQ := .c [[90,210,338,594],[326,354],[368,848],[1161],[1285],[2322],[2626]]
theorem simple11 : Fast.qOK 12 [] start11 (candidates 12 4 start11) 16 easy11 := by decide +kernel
theorem root11 : Route start11 three := easy (Fast.extendStep (by decide +kernel) simple11)
def easy12 : Fast.TreeQ := .c [[45,297],[75,201],[210,338],[326,354],[353],[1161],[1285],[1601],[2322],[2569],[2626]]
theorem simple12 : Fast.qOK 12 [] start12 (candidates 12 4 start12) 16 easy12 := by decide +kernel
theorem root12 : Route start12 three := easy (Fast.extendStep (by decide +kernel) simple12)
def easy13 : Fast.TreeQ := .c [[141,153,1161],[165,1157,1188],[204,652,1164],[1037,1068],[1217],[1285,1412]]
theorem simple13 : Fast.qOK 12 [] start13 (candidates 12 4 start13) 16 easy13 := by decide +kernel
theorem root13 : Route start13 three := easy (Fast.extendStep (by decide +kernel) simple13)
def easy14 : Fast.TreeQ := .c [[30,60,284,540],[90,282,538],[150,278],[270],[281,792],[1300],[2322]]
theorem simple14 : Fast.qOK 12 [] start14 (candidates 12 4 start14) 16 easy14 := by decide +kernel
theorem root14 : Route start14 three := easy (Fast.extendStep (by decide +kernel) simple14)
#print axioms root14
end Uneven
