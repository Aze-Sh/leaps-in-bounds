import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy60 : Fast.TreeQ := .c [[75,90],[269,15,270],[326,1286,278],[2322,282,1298],[1297,1300],[284,1052,30],[54,150,534,1046],[3078,1038],[1050,1035,1043],[3075]]
theorem simple60 : Fast.qOK 12 [] start60 (candidates 12 4 start60) 16 easy60 := by decide +kernel
theorem root60 : Route start60 three := easy (Fast.extendStep (by decide +kernel) simple60)
def easy61 : Fast.TreeQ := .c [[90,75],[269,15,1037],[39,165,1061],[1068,1188],[1541,1157],[1035,3075],[1161,1217,1185],[1313,3105]]
theorem simple61 : Fast.qOK 12 [] start61 (candidates 12 4 start61) 16 easy61 := by decide +kernel
theorem root61 : Route start61 three := easy (Fast.extendStep (by decide +kernel) simple61)
def easy62 : Fast.TreeQ := .c [[75,1035],[210,240,464],[353,368,480],[432,1328],[848],[1043,1297],[3075,3078]]
theorem simple62 : Fast.qOK 12 [] start62 (candidates 12 4 start62) 16 easy62 := by decide +kernel
theorem root62 : Route start62 three := easy (Fast.extendStep (by decide +kernel) simple62)
def easy63 : Fast.TreeQ := .c [[75,1035],[165,1157,1185],[594,2626],[1037,1161],[1043,1297],[1217,1601],[1285,1313],[1412],[1541],[1546],[3075,3105]]
theorem simple63 : Fast.qOK 12 [] start63 (candidates 12 4 start63) 16 easy63 := by decide +kernel
theorem root63 : Route start63 three := easy (Fast.extendStep (by decide +kernel) simple63)
def easy64 : Fast.TreeQ := .c [[39,102],[108,204],[156,180],[198,452,708],[354],[396],[464],[1570],[3075]]
theorem simple64 : Fast.qOK 12 [] start64 (candidates 12 4 start64) 16 easy64 := by decide +kernel
theorem root64 : Route start64 three := easy (Fast.extendStep (by decide +kernel) simple64)
def easy65 : Fast.TreeQ := .c [[39,165,1061],[177,1185],[228,1188,1248],[1068,1076],[1157,1217],[1285,1313],[1440],[3105]]
theorem simple65 : Fast.qOK 12 [] start65 (candidates 12 4 start65) 16 easy65 := by decide +kernel
theorem root65 : Route start65 three := easy (Fast.extendStep (by decide +kernel) simple65)
def easy66 : Fast.TreeQ := .c [[54,306],[99,353,354],[201],[210,338],[297,305],[480],[525,2569],[1314,1328],[2322]]
theorem simple66 : Fast.qOK 12 [] start66 (candidates 12 4 start66) 16 easy66 := by decide +kernel
theorem root66 : Route start66 three := easy (Fast.extendStep (by decide +kernel) simple66)
def easy67 : Fast.TreeQ := .c [[75,586],[588,708,712],[594,2626],[1043,1297],[1313,3105],[1546],[1601],[3075]]
theorem simple67 : Fast.qOK 12 [] start67 (candidates 12 4 start67) 16 easy67 := by decide +kernel
theorem root67 : Route start67 three := easy (Fast.extendStep (by decide +kernel) simple67)
def easy68 : Fast.TreeQ := .c [[75],[180],[210,464],[225,480],[452,708],[1546],[1601],[2569],[2626],[3075]]
theorem simple68 : Fast.qOK 12 [] start68 (candidates 12 4 start68) 16 easy68 := by decide +kernel
theorem root68 : Route start68 three := easy (Fast.extendStep (by decide +kernel) simple68)
def easy69 : Fast.TreeQ := .c [[51,562],[594,2626],[708],[1043,1073,1297],[1080],[1313,3105],[1546],[3075]]
theorem simple69 : Fast.qOK 12 [] start69 (candidates 12 4 start69) 16 easy69 := by decide +kernel
theorem root69 : Route start69 three := easy (Fast.extendStep (by decide +kernel) simple69)
def easy70 : Fast.TreeQ := .c [[39,99],[57,105,297],[108],[165,177,225,1185],[201],[240,480,736],[353,609,1121],[561],[1632],[3075,3105]]
theorem simple70 : Fast.qOK 12 [] start70 (candidates 12 4 start70) 16 easy70 := by decide +kernel
theorem root70 : Route start70 three := easy (Fast.extendStep (by decide +kernel) simple70)
def easy71 : Fast.TreeQ := .c [[39,99],[75,201],[153],[165,180],[225,480],[354],[464],[1570],[2626],[3075]]
theorem simple71 : Fast.qOK 12 [] start71 (candidates 12 4 start71) 16 easy71 := by decide +kernel
theorem root71 : Route start71 three := easy (Fast.extendStep (by decide +kernel) simple71)
def easy72 : Fast.TreeQ := .c [[1570],[2626],[3075],[534,54],[1050,27],[2322,338],[39,165],[75,201],[99,225],[354,480]]
theorem simple72 : Fast.qOK 12 [] start72 (candidates 12 4 start72) 16 easy72 := by decide +kernel
theorem root72 : Route start72 three := easy (Fast.extendStep (by decide +kernel) simple72)
def easy73 : Fast.TreeQ := .c [[15,27,1035],[538,1050],[1043,1049,1297],[1080],[3075]]
theorem simple73 : Fast.qOK 12 [] start73 (candidates 12 4 start73) 16 easy73 := by decide +kernel
theorem root73 : Route start73 three := easy (Fast.extendStep (by decide +kernel) simple73)
def easy74 : Fast.TreeQ := .c [[39,1061],[141,269,1037],[216],[645,1157],[848],[904],[1052,1068,1164],[1161],[1188,1220],[3078],[3105]]
theorem simple74 : Fast.qOK 12 [] start74 (candidates 12 4 start74) 16 easy74 := by decide +kernel
theorem root74 : Route start74 three := easy (Fast.extendStep (by decide +kernel) simple74)
#print axioms root74
end Uneven
