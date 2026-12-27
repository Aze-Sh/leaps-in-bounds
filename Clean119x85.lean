import Labels119
namespace Uneven
open F5
open Twelve (Table adjacency valid equalNames name)
set_option maxHeartbeats 270000000
set_option maxRecDepth 100000
def easy85 : Fast.TreeQ := .c [[99,75,1091],[201,712],[1218,1220],[78,108,588],[228,240,736],[267,2307],[3075,1035],[1037,1548],[1546],[1601,1604,1632]]
theorem simple85 : Fast.qOK 12 [] start85 (candidates 12 4 start85) 16 easy85 := by decide +kernel
theorem root85 : Route start85 three := easy (Fast.extendStep (by decide +kernel) simple85)
def easy86 : Fast.TreeQ := .c [[60],[51,99,291],[368,353,354],[450,960],[833,323],[1091,3075],[2307]]
theorem simple86 : Fast.qOK 12 [] start86 (candidates 12 4 start86) 16 easy86 := by decide +kernel
theorem root86 : Route start86 three := easy (Fast.extendStep (by decide +kernel) simple86)
def easy87 : Fast.TreeQ := .c [[27,75,267],[147,275,387],[263,291,323,771,1283,2307],[297,305],[338,354],[531,547,2563],[778,786,1794],[785,833,897],[1297],[1410],[2322],[2433],[3075]]
theorem simple87 : Fast.qOK 12 [] start87 (candidates 12 4 start87) 16 easy87 := by decide +kernel
theorem root87 : Route start87 three := easy (Fast.extendStep (by decide +kernel) simple87)
def easy88 : Fast.TreeQ := .c [[78,75],[201],[673,547],[1570],[2322,2307],[2433],[99,39],[54,534,1046],[267,263],[1286,3078],[135,147,1155],[27,531],[1050,1106],[1091,3075],[2563]]
theorem simple88 : Fast.qOK 12 [] start88 (candidates 12 4 start88) 16 easy88 := by decide +kernel
theorem root88 : Route start88 three := easy (Fast.extendStep (by decide +kernel) simple88)
def easy89 : Fast.TreeQ := .c [[39,45],[60,108,120],[75,90],[102,228],[147,150],[156,180],[177,240],[201,204,216],[2307,2563,3075]]
theorem simple89 : Fast.qOK 12 [] start89 (candidates 12 4 start89) 16 easy89 := by decide +kernel
theorem root89 : Route start89 three := easy (Fast.extendStep (by decide +kernel) simple89)
#print axioms root89
end Uneven
