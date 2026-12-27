import FourPool
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def proof105 : Fast.TreeQ := .c [[57,561,568],[102,108,1124],[147],[198,326],[562,786],[646,708],[673],[785,792],[898],[1188,1220],[1217,1218],[1541,1604],[1576,1632],[2322]]
theorem simple105 : Fast.qOK 12 [] seed105 (readyFour seed105) 19 proof105 := by decide +kernel
theorem no105 : Fails seed105 := fromReady (by decide +kernel) simple105
def proof106 : Fast.TreeQ := .c [[57,120,312,568],[102,108,228,1124],[177,180],[225,673,736],[561,562,624],[646,708],[785,792],[1136,1248,1632],[1188,1220],[1217],[1541,1604],[1576]]
theorem simple106 : Fast.qOK 12 [] seed106 (readyFour seed106) 19 proof106 := by decide +kernel
theorem no106 : Fails seed106 := fromReady (by decide +kernel) simple106
def proof107 : Fast.TreeQ := .c [[1541,645],[1576,568],[562,624,561],[120,312,57],[45,269,141],[135,646],[177,673],[652,396,904],[792,785,281],[153,1161,393],[389,897,2433]]
theorem simple107 : Fast.qOK 12 [] seed107 (readyFour seed107) 19 proof107 := by decide +kernel
theorem no107 : Fails seed107 := fromReady (by decide +kernel) simple107
def proof108 : Fast.TreeQ := .c [[1541],[646,898],[1576,568],[326,450,338],[673,177,561],[57,312,120],[147,210,402],[216,464],[432,368],[960,848],[2322,786],[785,792],[114,562,624]]
theorem simple108 : Fast.qOK 12 [] seed108 (readyFour seed108) 19 proof108 := by decide +kernel
theorem no108 : Fails seed108 := fromReady (by decide +kernel) simple108
def proof109 : Fast.TreeQ := .c [[45],[114,120,368,624],[135,390,646],[210,338,450],[326],[561,562,568],[645,652],[673],[786,848],[898,960],[1541],[1576],[2322]]
theorem simple109 : Fast.qOK 12 [] seed109 (readyFour seed109) 19 proof109 := by decide +kernel
theorem no109 : Fails seed109 := fromReady (by decide +kernel) simple109
def proof110 : Fast.TreeQ := .c [[646,534,1542],[1541,1548],[673,177,561],[785,792],[1300,1046,1052],[3078,1038],[1576,1080,568],[540,30,60],[54,562],[624,120],[312,57],[1049,1050]]
theorem simple110 : Fast.qOK 12 [] seed110 (readyFour seed110) 19 proof110 := by decide +kernel
theorem no110 : Fails seed110 := fromReady (by decide +kernel) simple110
def proof111 : Fast.TreeQ := .c [[147,153],[1632,1576],[108,45,1068],[1076,1080],[562,568,561],[57,1049],[785,897],[898,904],[673,165,645],[652,1548],[1541,1037],[1161,141,393],[389,2433]]
theorem simple111 : Fast.qOK 12 [] seed111 (readyFour seed111) 19 proof111 := by decide +kernel
theorem no111 : Fails seed111 := fromReady (by decide +kernel) simple111
def proof112 : Fast.TreeQ := .c [[147],[673,561],[898,786],[785,792],[1541,1548],[1632,1576],[108,1068,60],[2322,282,278],[1300,1076,1052],[54,562,534],[30,540],[568,57,1080],[1049,1050]]
theorem simple112 : Fast.qOK 12 [] seed112 (readyFour seed112) 19 proof112 := by decide +kernel
theorem no112 : Fails seed112 := fromReady (by decide +kernel) simple112
def proof113 : Fast.TreeQ := .c [[141,153,393,1161],[147],[165,389,645],[269,270,396],[278,282,786,2322],[281,785,792],[534,562],[561,673],[652,904],[897,898],[1541],[1632],[2433]]
theorem simple113 : Fast.qOK 12 [] seed113 (readyFour seed113) 19 proof113 := by decide +kernel
theorem no113 : Fails seed113 := fromReady (by decide +kernel) simple113
def proof114 : Fast.TreeQ := .c [[114,240,368,624],[147,177],[216,464],[225,480,736],[278,282,338,402,786,2322],[432],[534,562],[561,673],[785,792,848],[898,960],[1541],[1632]]
theorem simple114 : Fast.qOK 12 [] seed114 (readyFour seed114) 19 proof114 := by decide +kernel
theorem no114 : Fails seed114 := fromReady (by decide +kernel) simple114
def proof115 : Fast.TreeQ := .c [[114,240,368,624],[165,225,673],[270,278],[338,786,848],[480,736,960],[534,562],[561],[645,652],[898],[1541],[1632],[2322]]
theorem simple115 : Fast.qOK 12 [] seed115 (readyFour seed115) 19 proof115 := by decide +kernel
theorem no115 : Fails seed115 := fromReady (by decide +kernel) simple115
def proof116 : Fast.TreeQ := .c [[114,240,368,624],[165,225,673],[534,562,786],[561],[645,652],[736,1248,1632],[848],[1106],[1157,1217],[1541,1542,1604],[2322],[3078]]
theorem simple116 : Fast.qOK 12 [] seed116 (readyFour seed116) 19 proof116 := by decide +kernel
theorem no116 : Fails seed116 := fromReady (by decide +kernel) simple116
def proof117 : Fast.TreeQ := .c [[792,785],[102,228],[1541,1604,1542],[534,562],[646,708],[3078,1094,1158],[1220,1217,1248],[1632,624,736],[225,177,673],[561]]
theorem simple117 : Fast.qOK 12 [] seed117 (readyFour seed117) 19 proof117 := by decide +kernel
theorem no117 : Fails seed117 := fromReady (by decide +kernel) simple117
def proof118 : Fast.TreeQ := .c [[147,150],[673,561],[1632,1604],[1541,1542],[562,534,786],[785,792],[898,646],[282,2322,278],[708,1220,198],[1217,1218],[1106,1094],[102,326],[1158,3078]]
theorem simple118 : Fast.qOK 12 [] seed118 (readyFour seed118) 19 proof118 := by decide +kernel
theorem no118 : Fails seed118 := fromReady (by decide +kernel) simple118
def proof119 : Fast.TreeQ := .c [[269,393],[105,609,225],[1161,1157,1217],[165,177,673],[195,449],[2433,897],[1541,1542],[3078,1094],[102,114,610],[1106,1218,1602],[2626,834],[833,1601],[848,368,624],[1632,1248],[240,480]]
theorem simple119 : Fast.qOK 12 [] seed119 (readyFour seed119) 19 proof119 := by decide +kernel
theorem no119 : Fails seed119 := fromReady (by decide +kernel) simple119
def proof120 : Fast.TreeQ := .c [[102,610],[105,225,609],[135,165,389,1157],[177,673],[269,270],[393,897,2433],[624,1632],[833,1601],[1094,1158,1542,3078],[1161,1217],[1248],[1412],[1541],[1602,2626]]
theorem simple120 : Fast.qOK 12 [] seed120 (readyFour seed120) 19 proof120 := by decide +kernel
theorem no120 : Fails seed120 := fromReady (by decide +kernel) simple120
def proof121 : Fast.TreeQ := .c [[105,609],[2322,278],[673,165],[102,326,1094],[270,269],[1106,1218,1602],[195,1217],[1161,393],[1632,610],[2626,834],[833,1601],[898,897],[2433,389],[1541,1542],[3078,1158],[150,135,390],[1157,1412]]
theorem simple121 : Fast.qOK 12 [] seed121 (readyFour seed121) 19 proof121 := by decide +kernel
theorem no121 : Fails seed121 := fromReady (by decide +kernel) simple121
def proof122 : Fast.TreeQ := .c [[75,579],[102,610],[135,165,389,1157],[180,1188],[225,1217,1248],[269,393],[519,643,2563],[778],[833,897],[1124,1136,1632],[1161],[1412],[1541,1601],[1602,2626],[2433]]
theorem simple122 : Fast.qOK 12 [] seed122 (readyFour seed122) 19 proof122 := by decide +kernel
theorem no122 : Fails seed122 := fromReady (by decide +kernel) simple122
def proof123 : Fast.TreeQ := .c [[75,195,579],[147,643,135],[898,897],[833,834],[1546,1542,1602],[519,2563],[2433,393,389],[165,1188,1157],[1412,1158],[3078,1094],[102,610],[2626,594],[1106,1218],[1076,1068,1124],[1632,1601],[1217,1161],[1037,1541]]
theorem simple123 : Fast.qOK 12 [] seed123 (readyFour seed123) 19 proof123 := by decide +kernel
theorem no123 : Fails seed123 := fromReady (by decide +kernel) simple123
def proof124 : Fast.TreeQ := .c [[2322,786],[75,195,579],[147,643,135],[269,393,389],[2433,897],[165,1188,1157],[1161,1217],[1218,1602],[1412,390],[326,102],[1124,1632],[519,1541],[1601,833],[2563,2626],[594,610,834],[778,898]]
theorem simple124 : Fast.qOK 12 [] seed124 (readyFour seed124) 19 proof124 := by decide +kernel
theorem no124 : Fails seed124 := fromReady (by decide +kernel) simple124
#print axioms no124
end Twelve
