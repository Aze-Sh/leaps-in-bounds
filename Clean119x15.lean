import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy15 : Fast.TreeQ := .c [[75],[2569],[210,464],[297,353],[354,480],[452,228],[180,432],[225,1248],[1440]]
theorem simple15 : Fast.qOK 12 [] start15 (candidates 12 4 start15) 16 easy15 := by decide +kernel
theorem root15 : Route start15 three := easy (Fast.extendStep (by decide +kernel) simple15)
def easy16 : Fast.TreeQ := .c [[105,201],[297,353],[326,354],[368],[609],[1286,3078],[2322]]
theorem simple16 : Fast.qOK 12 [] start16 (candidates 12 4 start16) 16 easy16 := by decide +kernel
theorem root16 : Route start16 three := easy (Fast.extendStep (by decide +kernel) simple16)
def easy17 : Fast.TreeQ := .c [[105,108],[165,225],[201],[240,368,480],[297,353],[354],[609,736,1632],[1440],[2322]]
theorem simple17 : Fast.qOK 12 [] start17 (candidates 12 4 start17) 16 easy17 := by decide +kernel
theorem root17 : Route start17 three := easy (Fast.extendStep (by decide +kernel) simple17)
def easy18 : Fast.TreeQ := .c [[165],[1632,609],[2322,278],[1300,284],[270,396],[60,108],[156,153],[201,105],[281,297]]
theorem simple18 : Fast.qOK 12 [] start18 (candidates 12 4 start18) 16 easy18 := by decide +kernel
theorem root18 : Route start18 three := easy (Fast.extendStep (by decide +kernel) simple18)
def easy19 : Fast.TreeQ := .c [[75,201],[153],[210,464],[297,353],[354],[432],[582,1602,2626],[3078]]
theorem simple19 : Fast.qOK 12 [] start19 (candidates 12 4 start19) 16 easy19 := by decide +kernel
theorem root19 : Route start19 three := easy (Fast.extendStep (by decide +kernel) simple19)
def easy20 : Fast.TreeQ := .c [[75,78],[201],[210,338],[297,353],[326,354],[534,582],[1286,3078],[1602,2626],[2322]]
theorem simple20 : Fast.qOK 12 [] start20 (candidates 12 4 start20) 16 easy20 := by decide +kernel
theorem root20 : Route start20 three := easy (Fast.extendStep (by decide +kernel) simple20)
def easy21 : Fast.TreeQ := .c [[75,105,201],[108,616],[153],[165],[297],[568,600],[586,594,610,2626],[609,1632],[712]]
theorem simple21 : Fast.qOK 12 [] start21 (candidates 12 4 start21) 16 easy21 := by decide +kernel
theorem root21 : Route start21 three := easy (Fast.extendStep (by decide +kernel) simple21)
def easy22 : Fast.TreeQ := .c [[75,201],[153],[165,180],[225,353,480],[297],[354],[432,464],[1440],[2626]]
theorem simple22 : Fast.qOK 12 [] start22 (candidates 12 4 start22) 16 easy22 := by decide +kernel
theorem root22 : Route start22 three := easy (Fast.extendStep (by decide +kernel) simple22)
def easy23 : Fast.TreeQ := .c [[75,201],[165,225],[297,353],[338,354],[480,1440],[534],[2322],[2626]]
theorem simple23 : Fast.qOK 12 [] start23 (candidates 12 4 start23) 16 easy23 := by decide +kernel
theorem root23 : Route start23 three := easy (Fast.extendStep (by decide +kernel) simple23)
def easy24 : Fast.TreeQ := .c [[141,153,1161],[165],[594,2626],[652,1548],[1037,1068],[1285,1541],[1546]]
theorem simple24 : Fast.qOK 12 [] start24 (candidates 12 4 start24) 16 easy24 := by decide +kernel
theorem root24 : Route start24 three := easy (Fast.extendStep (by decide +kernel) simple24)
def easy25 : Fast.TreeQ := .c [[141,153,1161],[165],[269,281],[396],[1037,1068],[1285,1300],[1541],[2322],[2626]]
theorem simple25 : Fast.qOK 12 [] start25 (candidates 12 4 start25) 16 easy25 := by decide +kernel
theorem root25 : Route start25 three := easy (Fast.extendStep (by decide +kernel) simple25)
def easy26 : Fast.TreeQ := .c [[1314,1298],[2322,278],[2569,525],[51,39],[165,141],[652,396],[201,153,1161],[270,15,269],[297,281],[1285,1297],[1035,1043,3075]]
theorem simple26 : Fast.qOK 12 [] start26 (candidates 12 4 start26) 16 easy26 := by decide +kernel
theorem root26 : Route start26 three := easy (Fast.extendStep (by decide +kernel) simple26)
def easy27 : Fast.TreeQ := .c [[54,150,278,1046],[282,284],[1050,1298],[1076,1300],[1286,3078],[1297],[2322]]
theorem simple27 : Fast.qOK 12 [] start27 (candidates 12 4 start27) 16 easy27 := by decide +kernel
theorem root27 : Route start27 three := easy (Fast.extendStep (by decide +kernel) simple27)
def easy28 : Fast.TreeQ := .c [[180,228,240],[210,216,464],[452,480],[562,624],[736],[848],[1440],[1576],[2569]]
theorem simple28 : Fast.qOK 12 [] start28 (candidates 12 4 start28) 16 easy28 := by decide +kernel
theorem root28 : Route start28 three := easy (Fast.extendStep (by decide +kernel) simple28)
def easy29 : Fast.TreeQ := .c [[594,2626],[1297,1285],[1546,1542],[3078,1158],[165,1188,1157],[1412],[1076,1068],[1161,1037],[1541]]
theorem simple29 : Fast.qOK 12 [] start29 (candidates 12 4 start29) 16 easy29 := by decide +kernel
theorem root29 : Route start29 three := easy (Fast.extendStep (by decide +kernel) simple29)
#print axioms root29
end Uneven
