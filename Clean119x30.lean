import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy30 : Fast.TreeQ := .c [[165,1157,1188],[269,1285],[326],[594,2626],[1161],[1297],[1412],[1541],[2322]]
theorem simple30 : Fast.qOK 12 [] start30 (candidates 12 4 start30) 16 easy30 := by decide +kernel
theorem root30 : Route start30 three := easy (Fast.extendStep (by decide +kernel) simple30)
def easy31 : Fast.TreeQ := .c [[15,269,1037],[90,594],[165,1157,1188],[1068],[1161],[1541],[1546],[2626]]
theorem simple31 : Fast.qOK 12 [] start31 (candidates 12 4 start31) 16 easy31 := by decide +kernel
theorem root31 : Route start31 three := easy (Fast.extendStep (by decide +kernel) simple31)
def easy32 : Fast.TreeQ := .c [[201,204],[108,228],[156,396],[165,180,1188],[1440,480],[240,464],[736,708],[198,452,1220]]
theorem simple32 : Fast.qOK 12 [] start32 (candidates 12 4 start32) 16 easy32 := by decide +kernel
theorem root32 : Route start32 three := easy (Fast.extendStep (by decide +kernel) simple32)
def easy33 : Fast.TreeQ := .c [[165,1188],[561,57],[297,281],[1080,60],[108,204],[201,153],[156,396],[198,708,1220]]
theorem simple33 : Fast.qOK 12 [] start33 (candidates 12 4 start33) 16 easy33 := by decide +kernel
theorem root33 : Route start33 three := easy (Fast.extendStep (by decide +kernel) simple33)
def easy34 : Fast.TreeQ := .c [[39],[75],[180,404],[269,1285],[408],[1297],[1412],[1541],[1570,1602],[2626],[3075]]
theorem simple34 : Fast.qOK 12 [] start34 (candidates 12 4 start34) 16 easy34 := by decide +kernel
theorem root34 : Route start34 three := easy (Fast.extendStep (by decide +kernel) simple34)
def easy35 : Fast.TreeQ := .c [[39],[75],[180,404],[326],[464],[1285,1412],[1314],[1541,1545],[1576],[2322],[2569],[3075]]
theorem simple35 : Fast.qOK 12 [] start35 (candidates 12 4 start35) 16 easy35 := by decide +kernel
theorem root35 : Route start35 three := easy (Fast.extendStep (by decide +kernel) simple35)
def easy36 : Fast.TreeQ := .c [[39,165,1061],[75],[269,1285],[326],[1157,1161,1185,1217],[1188,1412],[1297,1313],[1541],[2322],[3075,3105]]
theorem simple36 : Fast.qOK 12 [] start36 (candidates 12 4 start36) 16 easy36 := by decide +kernel
theorem root36 : Route start36 three := easy (Fast.extendStep (by decide +kernel) simple36)
def easy37 : Fast.TreeQ := .c [[75,201],[108,204,588],[198,326],[269,396],[652,708,712],[1297],[2322],[3075]]
theorem simple37 : Fast.qOK 12 [] start37 (candidates 12 4 start37) 16 easy37 := by decide +kernel
theorem root37 : Route start37 three := easy (Fast.extendStep (by decide +kernel) simple37)
def easy38 : Fast.TreeQ := .c [[75,201],[108],[198,326],[353,480],[708,712,736],[848],[1297],[1601],[2322],[2626],[3075]]
theorem simple38 : Fast.qOK 12 [] start38 (candidates 12 4 start38) 16 easy38 := by decide +kernel
theorem root38 : Route start38 three := easy (Fast.extendStep (by decide +kernel) simple38)
def easy39 : Fast.TreeQ := .c [[27,1049],[198,326],[305,1297],[480],[708],[848],[2322],[2626],[3075]]
theorem simple39 : Fast.qOK 12 [] start39 (candidates 12 4 start39) 16 easy39 := by decide +kernel
theorem root39 : Route start39 three := easy (Fast.extendStep (by decide +kernel) simple39)
def easy40 : Fast.TreeQ := .c [[75,1035],[353,480],[432,464],[848],[1297],[1542,1546],[1601],[2626],[3075,3078]]
theorem simple40 : Fast.qOK 12 [] start40 (candidates 12 4 start40) 16 easy40 := by decide +kernel
theorem root40 : Route start40 three := easy (Fast.extendStep (by decide +kernel) simple40)
def easy41 : Fast.TreeQ := .c [[39],[75,201,585],[326],[353],[712],[1091,1601],[1285],[1298,1314],[2322],[2569],[3075]]
theorem simple41 : Fast.qOK 12 [] start41 (candidates 12 4 start41) 16 easy41 := by decide +kernel
theorem root41 : Route start41 three := easy (Fast.extendStep (by decide +kernel) simple41)
def easy42 : Fast.TreeQ := .c [[27,90],[39,54],[114,210,338,594,1106],[326,354],[562],[848],[1091,3075],[1161],[2322],[2626]]
theorem simple42 : Fast.qOK 12 [] start42 (candidates 12 4 start42) 16 easy42 := by decide +kernel
theorem root42 : Route start42 three := easy (Fast.extendStep (by decide +kernel) simple42)
def easy43 : Fast.TreeQ := .c [[27,75],[39,45],[105,201,585],[326],[537,553,2569],[712],[1091,1601],[1161],[2322],[3075]]
theorem simple43 : Fast.qOK 12 [] start43 (candidates 12 4 start43) 16 easy43 := by decide +kernel
theorem root43 : Route start43 three := easy (Fast.extendStep (by decide +kernel) simple43)
def easy44 : Fast.TreeQ := .c [[27,75],[39,45],[54],[99,354],[201,1161],[210,338,1106],[326],[1091,1601],[2322],[2569],[2626],[3075]]
theorem simple44 : Fast.qOK 12 [] start44 (candidates 12 4 start44) 16 easy44 := by decide +kernel
theorem root44 : Route start44 three := easy (Fast.extendStep (by decide +kernel) simple44)
#print axioms root44
end Uneven
