import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy75 : Fast.TreeQ := .c [[99,225,609,1121],[228,736,1248],[624,1632],[673,705],[904],[1440],[1576],[2433],[2569],[3105]]
theorem simple75 : Fast.qOK 12 [] start75 (candidates 12 4 start75) 16 easy75 := by decide +kernel
theorem root75 : Route start75 three := easy (Fast.extendStep (by decide +kernel) simple75)
def easy76 : Fast.TreeQ := .c [[147,210,402],[216,464],[338,354,450],[390,404,452],[848],[904],[1218],[1440],[1576],[2322],[2433],[2569],[3105]]
theorem simple76 : Fast.qOK 12 [] start76 (candidates 12 4 start76) 16 easy76 := by decide +kernel
theorem root76 : Route start76 three := easy (Fast.extendStep (by decide +kernel) simple76)
def easy77 : Fast.TreeQ := .c [[39,1062],[114,354,1122],[216],[562,1074],[848],[904],[1050,1106],[1076,1124,1136],[1218],[1440],[1576],[2433],[2569],[3078],[3105]]
theorem simple77 : Fast.qOK 12 [] start77 (candidates 12 4 start77) 16 easy77 := by decide +kernel
theorem root77 : Route start77 three := easy (Fast.extendStep (by decide +kernel) simple77)
def easy78 : Fast.TreeQ := .c [[27,57,281,537],[39],[60,312,568],[216],[297,305],[792,848],[904],[1440],[1576],[2433],[2569],[3078],[3105]]
theorem simple78 : Fast.qOK 12 [] start78 (candidates 12 4 start78) 16 easy78 := by decide +kernel
theorem root78 : Route start78 three := easy (Fast.extendStep (by decide +kernel) simple78)
#print axioms root78
end Uneven
