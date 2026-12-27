import FourPool
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def proof1046 : Fast.TreeQ := .c [[585,705],[449,960],[1920],[645,646],[720,624],[864],[1569,1584],[1136,1080],[57,58],[1560,540],[2059,2062],[526,30],[1046,2070],[2182]]
theorem simple1046 : Fast.qOK 12 [] seed1046 (readyFour seed1046) 19 proof1046 := by decide +kernel
theorem no1046 : Fails seed1046 := fromReady (by decide +kernel) simple1046
def proof1047 : Fast.TreeQ := .c [[150,178,402],[212,240,720],[278,774,788],[305,432,816],[480,864,960],[624],[646,660],[705,833],[801,804],[834,898],[912,1808,1920],[1345,1793],[1569],[1800],[2062,2070,2182],[2817]]
theorem simple1047 : Fast.qOK 12 [] seed1047 (readyFour seed1047) 19 proof1047 := by decide +kernel
theorem no1047 : Fails seed1047 := fromReady (by decide +kernel) simple1047
def proof1048 : Fast.TreeQ := .c [[300],[394],[275,263],[326],[417,480],[864],[1584,562],[2578],[178,166],[550],[1188,1248],[1472,1224],[204,141],[1128,106],[43,2059],[2182,2055],[2061,2309]]
theorem simple1048 : Fast.qOK 12 [] seed1048 (readyFour seed1048) 19 proof1048 := by decide +kernel
theorem no1048 : Fails seed1048 := fromReady (by decide +kernel) simple1048
def proof1049 : Fast.TreeQ := .c [[275],[1188],[2578],[102,108],[300,269],[141,204],[178,114,210],[212,720],[1136,1128],[1065,1289],[2242,1218],[1224,1416],[1285,1793],[1800,1808],[2817,2309],[2055,2061]]
theorem simple1049 : Fast.qOK 12 [] seed1049 (readyFour seed1049) 19 proof1049 := by decide +kernel
theorem no1049 : Fails seed1049 := fromReady (by decide +kernel) simple1049
def proof1050 : Fast.TreeQ := .c [[387,323],[432,178],[643,547,579],[960,720],[864,610,624],[593,83],[1412,396,2436],[156,60,1052],[300,1068],[2100,1076],[114,51,58],[305,57,561],[1080,1136,1584]]
theorem simple1050 : Fast.qOK 12 [] seed1050 (readyFour seed1050) 19 proof1050 := by decide +kernel
theorem no1050 : Fails seed1050 := fromReady (by decide +kernel) simple1050
def proof1051 : Fast.TreeQ := .c [[305,57],[323,1091],[533,540],[643,1666],[804,300],[960,1472],[2100,60,1076],[2242,202,1218],[1050,1052,1080],[1068,1128],[1098,1162,1224],[1164]]
theorem simple1051 : Fast.qOK 12 [] seed1051 (readyFour seed1051) 19 proof1051 := by decide +kernel
theorem no1051 : Fails seed1051 := fromReady (by decide +kernel) simple1051
def proof1052 : Fast.TreeQ := .c [[51,83,114],[86,150,278,534],[178,402,432],[275,277,305],[323,326,834],[387,390,898],[396,404,900,1412,2436],[531,533,561,593],[538,562,594,658,786,1554,2578],[547,550,610],[579,643],[624,720],[646,660],[774,788,804],[816,864],[912,960]]
theorem simple1052 : Fast.qOK 12 [] seed1052 (readyFour seed1052) 19 proof1052 := by decide +kernel
theorem no1052 : Fails seed1052 := fromReady (by decide +kernel) simple1052
#print axioms no1052
end Twelve
