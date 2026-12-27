import PieceBTinyChunk1
namespace Fast
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 62000
def trB50 : TreeQ := (.c [[39,45,165],[177],[201],[228,1188,1220],[297],[568],[1062,1068,1076],[1157,1158],[1218],[1285,1286],[1440],[2569],[3078]])
theorem checkB50 : qOK 12 endList [370,412,590,1051,1633,899,2133,2218,2852,3400,3728] (candidates 12 4 [370,412,590,1051,1633,899,2133,2218,2852,3400,3728]) 17 trB50 := by decide +kernel
#print axioms checkB50
def trB51 : TreeQ := (.c [[39,45,165],[108,588],[177],[201,712],[297],[525,526,1548],[534],[568,600],[586,2626],[1068,1076],[1285],[1440],[2569]])
theorem checkB51 : qOK 12 endList [370,412,1222,1051,1633,899,2133,2218,2852,3400,3728] (candidates 12 4 [370,412,1222,1051,1633,899,2133,2218,2852,3400,3728]) 17 trB51 := by decide +kernel
#print axioms checkB51
def trB52 : TreeQ := .z
theorem checkB52 : qOK 12 endList [496,602,1165,1302,1633,899,2133,2218,2852,3400,3728] (candidates 12 4 [496,602,1165,1302,1633,899,2133,2218,2852,3400,3728]) 17 trB52 := by decide +kernel
#print axioms checkB52
def trB53 : TreeQ := (.c [[57,177],[102,108,228],[165,1188],[198,326],[201],[240,480],[297],[708,1220],[1218],[2569]])
theorem checkB53 : qOK 12 endList [412,1330,602,1039,1633,899,2133,2218,2852,3400,3728] (candidates 12 4 [412,1330,602,1039,1633,899,2133,2218,2852,3400,3728]) 17 trB53 := by decide +kernel
#print axioms checkB53
def trB54 : TreeQ := (.c [[15,39,45],[57,177],[108,1068],[165],[201,1161],[240,480],[297],[525,1037,1548],[1035,1049],[1285],[2569],[3075]])
theorem checkB54 : qOK 12 endList [412,1330,602,1222,1633,899,2133,2218,2852,3400,3728] (candidates 12 4 [412,1330,602,1222,1633,899,2133,2218,2852,3400,3728]) 17 trB54 := by decide +kernel
#print axioms checkB54
def trB55 : TreeQ := (.c [[54,150,278,534],[90,282],[165,1185,1188],[284,1300],[326],[1076],[1217],[1297,1298],[1313,3105],[1412],[2322]])
theorem checkB55 : qOK 12 endList [496,569,716,1634,1039,899,2133,2218,2852,3400,3728] (candidates 12 4 [496,569,716,1634,1039,899,2133,2218,2852,3400,3728]) 17 trB55 := by decide +kernel
#print axioms checkB55
def trB56 : TreeQ := .z
theorem checkB56 : qOK 12 endList [370,412,569,1252,1039,899,2133,2218,2852,3400,3728] (candidates 12 4 [370,412,569,1252,1039,899,2133,2218,2852,3400,3728]) 17 trB56 := by decide +kernel
#print axioms checkB56
def trB57 : TreeQ := .z
theorem checkB57 : qOK 12 endList [286,496,716,1069,1634,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,496,716,1069,1634,899,2133,2218,2852,3400,3728]) 17 trB57 := by decide +kernel
#print axioms checkB57
def trB58 : TreeQ := .z
theorem checkB58 : qOK 12 endList [716,1189,1302,313,1634,899,2133,2218,2852,3400,3728] (candidates 12 4 [716,1189,1302,313,1634,899,2133,2218,2852,3400,3728]) 17 trB58 := by decide +kernel
#print axioms checkB58
def trB59 : TreeQ := (.c [[39,165,1061],[75,1035],[1031,1037,1157,1285,1541],[1043,1297],[1068,1076,1188],[1158,1412],[1161,1185,1217],[1313,3105],[3075,3078]])
theorem checkB59 : qOK 12 endList [286,496,569,716,1634,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,496,569,716,1634,899,2133,2218,2852,3400,3728]) 17 trB59 := by decide +kernel
#print axioms checkB59
def trB60 : TreeQ := (.c [[15,30,270,1038],[54,150,278,534,1046],[75,90],[269,284],[282,1050,1298],[326,1286],[1035,1043,3075],[1052,1300],[1297],[2322],[3078]])
theorem checkB60 : qOK 12 endList [1189,496,569,716,1634,899,2133,2218,2852,3400,3728] (candidates 12 4 [1189,496,569,716,1634,899,2133,2218,2852,3400,3728]) 17 trB60 := by decide +kernel
#print axioms checkB60
def trB61 : TreeQ := (.c [[15,39],[75,90],[165,1061,1157,1185,1188],[269,1037],[1035,1161],[1068],[1217],[1313,3105],[1541],[3075]])
theorem checkB61 : qOK 12 endList [1302,496,569,716,1634,899,2133,2218,2852,3400,3728] (candidates 12 4 [1302,496,569,716,1634,899,2133,2218,2852,3400,3728]) 17 trB61 := by decide +kernel
#print axioms checkB61
def trB62 : TreeQ := .z
theorem checkB62 : qOK 12 endList [286,1189,569,716,1634,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,1189,569,716,1634,899,2133,2218,2852,3400,3728]) 17 trB62 := by decide +kernel
#print axioms checkB62
def trB63 : TreeQ := (.c [[75,1035],[165,1157,1185],[594,2626],[1037,1161],[1043,1297],[1217,1601],[1285,1313],[1412],[1541],[1546],[3075,3105]])
theorem checkB63 : qOK 12 endList [286,496,569,1126,716,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,496,569,1126,716,899,2133,2218,2852,3400,3728]) 17 trB63 := by decide +kernel
#print axioms checkB63
def trB64 : TreeQ := .z
theorem checkB64 : qOK 12 endList [602,1249,1549,1302,313,899,2133,2218,2852,3400,3728] (candidates 12 4 [602,1249,1549,1302,313,899,2133,2218,2852,3400,3728]) 17 trB64 := by decide +kernel
#print axioms checkB64
def trB65 : TreeQ := .z
theorem checkB65 : qOK 12 endList [370,412,617,1606,1051,899,2133,2218,2852,3400,3728] (candidates 12 4 [370,412,617,1606,1051,899,2133,2218,2852,3400,3728]) 17 trB65 := by decide +kernel
#print axioms checkB65
def trB66 : TreeQ := .z
theorem checkB66 : qOK 12 endList [632,412,1189,1606,1051,899,2133,2218,2852,3400,3728] (candidates 12 4 [632,412,1189,1606,1051,899,2133,2218,2852,3400,3728]) 17 trB66 := by decide +kernel
#print axioms checkB66
def trB67 : TreeQ := .z
theorem checkB67 : qOK 12 endList [286,496,1165,569,1126,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,496,1165,569,1126,899,2133,2218,2852,3400,3728]) 17 trB67 := by decide +kernel
#print axioms checkB67
def trB68 : TreeQ := .z
theorem checkB68 : qOK 12 endList [286,1165,1329,632,1126,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,1165,1329,632,1126,899,2133,2218,2852,3400,3728]) 17 trB68 := by decide +kernel
#print axioms checkB68
def trB69 : TreeQ := .z
theorem checkB69 : qOK 12 endList [286,496,617,1165,1126,899,2133,2218,2852,3400,3728] (candidates 12 4 [286,496,617,1165,1126,899,2133,2218,2852,3400,3728]) 17 trB69 := by decide +kernel
#print axioms checkB69
def trB70 : TreeQ := (.c [[39,99],[57,105,297],[108],[165,177,225,1185],[201],[240,480,736],[353,609,1121],[561],[1632],[3075,3105]])
theorem checkB70 : qOK 12 endList [412,1222,1330,602,1549,899,2133,2218,2852,3400,3728] (candidates 12 4 [412,1222,1330,602,1549,899,2133,2218,2852,3400,3728]) 17 trB70 := by decide +kernel
#print axioms checkB70
def trB71 : TreeQ := .z
theorem checkB71 : qOK 12 endList [632,1222,1329,286,1549,899,2133,2218,2852,3400,3728] (candidates 12 4 [632,1222,1329,286,1549,899,2133,2218,2852,3400,3728]) 17 trB71 := by decide +kernel
#print axioms checkB71
def trB72 : TreeQ := (.c [[27,75],[39,54],[99,225],[165],[201],[338,354],[480],[534],[1050],[1570],[2322],[2626],[3075]])
theorem checkB72 : qOK 12 endList [412,632,1222,1329,1549,899,2133,2218,2852,3400,3728] (candidates 12 4 [412,632,1222,1329,1549,899,2133,2218,2852,3400,3728]) 17 trB72 := by decide +kernel
#print axioms checkB72
def trB73 : TreeQ := .z
theorem checkB73 : qOK 12 endList [370,412,617,1189,1606,899,2133,2218,2852,3400,3728] (candidates 12 4 [370,412,617,1189,1606,899,2133,2218,2852,3400,3728]) 17 trB73 := by decide +kernel
#print axioms checkB73
def trB74 : TreeQ := (.c [[39,1061],[141,269,1037],[216],[645,1157],[848],[904],[1052,1068,1164],[1161],[1188,1220],[3078],[3105]])
theorem checkB74 : qOK 12 endList [406,569,1138,481,590,1795,2133,2218,2852,3400,3728] (candidates 12 4 [406,569,1138,481,590,1795,2133,2218,2852,3400,3728]) 17 trB74 := by decide +kernel
#print axioms checkB74
end Fast
