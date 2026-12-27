import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy45 : Fast.TreeQ := .c [[39,102],[75,90],[108],[198,210],[326],[594,610,2626],[708,712],[848],[1285],[3075]]
theorem simple45 : Fast.qOK 12 [] start45 (candidates 12 4 start45) 16 easy45 := by decide +kernel
theorem root45 : Route start45 three := easy (Fast.extendStep (by decide +kernel) simple45)
def easy46 : Fast.TreeQ := .c [[177],[210],[326],[1285],[2569],[2626],[27,1049],[39,45],[201,1161],[75,99,1091],[353,297],[1601,1569],[1065,3105],[3075]]
theorem simple46 : Fast.qOK 12 [] start46 (candidates 12 4 start46) 16 easy46 := by decide +kernel
theorem root46 : Route start46 three := easy (Fast.extendStep (by decide +kernel) simple46)
def easy47 : Fast.TreeQ := .c [[39,1059],[75,201],[712],[1043,1091,3075],[1161],[1285,1297,1313],[1601],[2626],[3105]]
theorem simple47 : Fast.qOK 12 [] start47 (candidates 12 4 start47) 16 easy47 := by decide +kernel
theorem root47 : Route start47 three := easy (Fast.extendStep (by decide +kernel) simple47)
def easy48 : Fast.TreeQ := .c [[108],[2626],[1297,1043],[3075,1091],[75,201],[1218,198],[1601,1632],[708,712,736]]
theorem simple48 : Fast.qOK 12 [] start48 (candidates 12 4 start48) 16 easy48 := by decide +kernel
theorem root48 : Route start48 three := easy (Fast.extendStep (by decide +kernel) simple48)
def easy49 : Fast.TreeQ := .c [[108,102],[326,198],[848,594],[2626,610],[3075,1091],[1218,210],[90,75],[99,353],[201,712],[708,736],[240,480],[1601,1632]]
theorem simple49 : Fast.qOK 12 [] start49 (candidates 12 4 start49) 16 easy49 := by decide +kernel
theorem root49 : Route start49 three := easy (Fast.extendStep (by decide +kernel) simple49)
def easy50 : Fast.TreeQ := .c [[201],[568],[2569],[177,165],[297,45],[39,1062],[1440,1188],[228,1220],[1068,1076],[1218,1158],[1157,1285],[1286,3078]]
theorem simple50 : Fast.qOK 12 [] start50 (candidates 12 4 start50) 16 easy50 := by decide +kernel
theorem root50 : Route start50 three := easy (Fast.extendStep (by decide +kernel) simple50)
def easy51 : Fast.TreeQ := .c [[39,45,165],[108,588],[177],[201,712],[297],[525,526,1548],[534],[568,600],[586,2626],[1068,1076],[1285],[1440],[2569]]
theorem simple51 : Fast.qOK 12 [] start51 (candidates 12 4 start51) 16 easy51 := by decide +kernel
theorem root51 : Route start51 three := easy (Fast.extendStep (by decide +kernel) simple51)
def easy52 : Fast.TreeQ := .c [[39,51],[57,60,1080],[102,108],[198,708],[281,297],[1218],[2569],[3075]]
theorem simple52 : Fast.qOK 12 [] start52 (candidates 12 4 start52) 16 easy52 := by decide +kernel
theorem root52 : Route start52 three := easy (Fast.extendStep (by decide +kernel) simple52)
def easy53 : Fast.TreeQ := .c [[57,177],[102,108,228],[165,1188],[198,326],[201],[240,480],[297],[708,1220],[1218],[2569]]
theorem simple53 : Fast.qOK 12 [] start53 (candidates 12 4 start53) 16 easy53 := by decide +kernel
theorem root53 : Route start53 three := easy (Fast.extendStep (by decide +kernel) simple53)
def easy54 : Fast.TreeQ := .c [[201,1161],[480,240],[1285,1037],[2569,525],[1548,1068],[108,45],[297,57],[177,165],[39,15],[1049,1035],[3075]]
theorem simple54 : Fast.qOK 12 [] start54 (candidates 12 4 start54) 16 easy54 := by decide +kernel
theorem root54 : Route start54 three := easy (Fast.extendStep (by decide +kernel) simple54)
def easy55 : Fast.TreeQ := .c [[54,150,278,534],[90,282],[165,1185,1188],[284,1300],[326],[1076],[1217],[1297,1298],[1313,3105],[1412],[2322]]
theorem simple55 : Fast.qOK 12 [] start55 (candidates 12 4 start55) 16 easy55 := by decide +kernel
theorem root55 : Route start55 three := easy (Fast.extendStep (by decide +kernel) simple55)
def easy56 : Fast.TreeQ := .c [[201,712],[534,582],[586,588],[1297,1313],[1570,1602],[1601],[2626],[3105]]
theorem simple56 : Fast.qOK 12 [] start56 (candidates 12 4 start56) 16 easy56 := by decide +kernel
theorem root56 : Route start56 three := easy (Fast.extendStep (by decide +kernel) simple56)
def easy57 : Fast.TreeQ := .c [[51,561],[75],[153,537],[568],[1043,1297],[1158,1412],[1217],[2569],[3075,3078]]
theorem simple57 : Fast.qOK 12 [] start57 (candidates 12 4 start57) 16 easy57 := by decide +kernel
theorem root57 : Route start57 three := easy (Fast.extendStep (by decide +kernel) simple57)
def easy58 : Fast.TreeQ := .c [[15,75,1035],[90,210],[240,464,480],[538],[848],[1545,2569],[3075]]
theorem simple58 : Fast.qOK 12 [] start58 (candidates 12 4 start58) 16 easy58 := by decide +kernel
theorem root58 : Route start58 three := easy (Fast.extendStep (by decide +kernel) simple58)
def easy59 : Fast.TreeQ := .c [[39,165,1061],[75,1035],[1031,1037,1157,1285,1541],[1043,1297],[1068,1076,1188],[1158,1412],[1161,1185,1217],[1313,3105],[3075,3078]]
theorem simple59 : Fast.qOK 12 [] start59 (candidates 12 4 start59) 16 easy59 := by decide +kernel
theorem root59 : Route start59 three := easy (Fast.extendStep (by decide +kernel) simple59)
#print axioms root59
end Uneven
