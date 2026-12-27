import FourPool
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def proof0 : Fast.TreeQ := .c [[705],[2626],[353,99],[75,15],[1604,1548],[2322,306],[2569,525],[652,526],[51,54,1074],[1122,1106],[1328,1300],[534,30,1046],[3078,1038],[1050,1052]]
theorem simple0 : Fast.qOK 12 [] seed0 (readyFour seed0) 19 proof0 := by decide +kernel
theorem no0 : Fails seed0 := fromReady (by decide +kernel) simple0
def proof1 : Fast.TreeQ := .c [[1604],[2626],[1122,99],[75,201],[705,649],[2322,306],[2569,525],[652,904],[51,147],[353,297,305],[1328,432],[269,281,393],[2433,401],[153,408]]
theorem simple1 : Fast.qOK 12 [] seed1 (readyFour seed1) 19 proof1 := by decide +kernel
theorem no1 : Fails seed1 := fromReady (by decide +kernel) simple1
def proof2 : Fast.TreeQ := .c [[1328,305],[51,99],[75,201],[353,297],[1122,102],[2433,393],[2626,582],[1604,708],[646,652],[204,396],[705,649],[904],[153,281],[269,525],[2569]]
theorem simple2 : Fast.qOK 12 [] seed2 (readyFour seed2) 19 proof2 := by decide +kernel
theorem no2 : Fails seed2 := fromReady (by decide +kernel) simple2
def proof3 : Fast.TreeQ := .c [[1328,306],[51,99],[75,195],[2322,338],[2569,525],[353,480,354],[1122,102],[1604,582,708],[2626,706],[705,960],[652,204],[646,390,198],[210,1218,450],[326,452]]
theorem simple3 : Fast.qOK 12 [] seed3 (readyFour seed3) 19 proof3 := by decide +kernel
theorem no3 : Fails seed3 := fromReady (by decide +kernel) simple3
def proof4 : Fast.TreeQ := .c [[75,99],[1122,354],[2569,525,649],[51,147],[201,153,393],[904,396,408],[269,281,297],[2433,449,401],[353,480],[305,1328,306,432],[404,464,402],[338,2322]]
theorem simple4 : Fast.qOK 12 [] seed4 (readyFour seed4) 19 proof4 := by decide +kernel
theorem no4 : Fails seed4 := fromReady (by decide +kernel) simple4
def proof5 : Fast.TreeQ := .c [[3078],[1049,153],[1548,525],[2569,649],[904,393],[75,201],[147,51],[297,305,353],[99,354,1122],[1106,1074],[1328,432],[480,464,449],[401,2433]]
theorem simple5 : Fast.qOK 12 [] seed5 (readyFour seed5) 19 proof5 := by decide +kernel
theorem no5 : Fails seed5 := fromReady (by decide +kernel) simple5
def proof6 : Fast.TreeQ := .c [[15,30,270,1038],[51,54,306,1074],[75,99],[278,338,2322],[353,354,480],[525,1548],[1046,1050,1052],[1106,1122],[1300,1328],[2569],[3078]]
theorem simple6 : Fast.qOK 12 [] seed6 (readyFour seed6) 19 proof6 := by decide +kernel
theorem no6 : Fails seed6 := fromReady (by decide +kernel) simple6
def proof7 : Fast.TreeQ := .c [[2433,449],[147,27,51],[1049,1050],[201,75],[15,525],[649,2569],[1548,1038],[3078,1046],[54,1074,306],[1328,305],[297,353],[480,354],[99,1122],[1106,338],[2322]]
theorem simple7 : Fast.qOK 12 [] seed7 (readyFour seed7) 19 proof7 := by decide +kernel
theorem no7 : Fails seed7 := fromReady (by decide +kernel) simple7
def proof8 : Fast.TreeQ := .c [[1604],[2569],[2626],[75,99],[180,54],[353,225],[2322,306],[51,1074],[3078,1046],[1300,1328],[1440,1248],[1122,1106],[1050,30],[534,526],[652,645],[673,705],[1217]]
theorem simple8 : Fast.qOK 12 [] seed8 (readyFour seed8) 19 proof8 := by decide +kernel
theorem no8 : Fails seed8 := fromReady (by decide +kernel) simple8
def proof9 : Fast.TreeQ := .c [[27,30,282,1050],[54,534,1046],[75,99],[156,284],[201,649,705],[526,652],[645],[904],[1074,1106,1122],[1217,1248],[1300],[1604],[2322],[2569],[2626],[3078]]
theorem simple9 : Fast.qOK 12 [] seed9 (readyFour seed9) 19 proof9 := by decide +kernel
theorem no9 : Fails seed9 := fromReady (by decide +kernel) simple9
def proof10 : Fast.TreeQ := .c [[27,30,282,1050],[39,54,1062],[75,99],[284,1300],[526,534],[705],[904],[1046,1074,1076],[1106,1122],[1121,1124,1248],[1604],[2322],[2569],[2626],[3078],[3105]]
theorem simple10 : Fast.qOK 12 [] seed10 (readyFour seed10) 19 proof10 := by decide +kernel
theorem no10 : Fails seed10 := fromReady (by decide +kernel) simple10
def proof11 : Fast.TreeQ := .c [[2322],[2626],[1604,1124],[75,99],[39,45,1061],[269,525,141],[2569,649],[904,652],[645,705],[201,1161,1217],[1157,1188],[1065,3105,1121],[1122,1248]]
theorem simple11 : Fast.qOK 12 [] seed11 (readyFour seed11) 19 proof11 := by decide +kernel
theorem no11 : Fails seed11 := fromReady (by decide +kernel) simple11
def proof12 : Fast.TreeQ := .c [[2626],[1604,1124],[2322,282],[75,27],[1217,1248,1121],[99,39],[3105,1065,1061],[1049,1050,1052],[284,1300],[534,30,54,1046],[1106,1122,1074],[3078,1038,1062],[1068,1076,1188]]
theorem simple12 : Fast.qOK 12 [] seed12 (readyFour seed12) 19 proof12 := by decide +kernel
theorem no12 : Fails seed12 := fromReady (by decide +kernel) simple12
def proof13 : Fast.TreeQ := .c [[2626],[1604,1548],[2322,282],[99,75],[27,1049],[284,156],[904,652,649],[2569,525],[526,15],[1248,1121,1217],[3105,1065],[705,201],[645,1157,141],[45,269,1037],[1161,1164]]
theorem simple13 : Fast.qOK 12 [] seed13 (readyFour seed13) 19 proof13 := by decide +kernel
theorem no13 : Fails seed13 := fromReady (by decide +kernel) simple13
def proof14 : Fast.TreeQ := .c [[2626],[75,99],[1604,1124],[2322,306],[2569,525],[652,645],[51,39],[180,1188,165],[45,1065,1061],[353,225,1121],[1122,1248],[673,705],[1157,1217,1185],[1440,1328],[1073,3105]]
theorem simple14 : Fast.qOK 12 [] seed14 (readyFour seed14) 19 proof14 := by decide +kernel
theorem no14 : Fails seed14 := fromReady (by decide +kernel) simple14
def proof15 : Fast.TreeQ := .c [[2626],[75,99],[1604,1124],[2322,306],[39,51],[147,401,177],[2433,417],[180,432],[408,281],[1122,1248,1121],[1217,225,1185],[353,297,305],[1188,1440],[1328,1073],[1061,1065,3105]]
theorem simple15 : Fast.qOK 12 [] seed15 (readyFour seed15) 19 proof15 := by decide +kernel
theorem no15 : Fails seed15 := fromReady (by decide +kernel) simple15
def proof16 : Fast.TreeQ := .c [[75],[1604],[2626],[180,432],[2322,306],[1328,305],[39,51],[147,401,153],[2433,393],[408,281],[297,45,269],[904,652,649],[2569,525],[141,645]]
theorem simple16 : Fast.qOK 12 [] seed16 (readyFour seed16) 19 proof16 := by decide +kernel
theorem no16 : Fails seed16 := fromReady (by decide +kernel) simple16
def proof17 : Fast.TreeQ := .c [[2322],[2626],[1604,1548],[2569,525],[75,15],[526,652],[1164,1037,1157],[45,1065],[1440,1248,1185],[3105,1121],[99,353,225],[1217,705],[165,645,673]]
theorem simple17 : Fast.qOK 12 [] seed17 (readyFour seed17) 19 proof17 := by decide +kernel
theorem no17 : Fails seed17 := fromReady (by decide +kernel) simple17
def proof18 : Fast.TreeQ := .c [[27,75],[99,225,353,1121],[147,177,401],[281,282,284,408],[297,305,417],[432,1440],[1049,1065],[1185,1217,1248],[1604],[2322],[2433],[2626],[3105]]
theorem simple18 : Fast.qOK 12 [] seed18 (readyFour seed18) 19 proof18 := by decide +kernel
theorem no18 : Fails seed18 := fromReady (by decide +kernel) simple18
def proof19 : Fast.TreeQ := .c [[2626],[1604,1548],[2322,282],[75,27,15],[147,401,153],[2433,393],[432,305],[526,652,525],[2569,649],[645,141],[904,408],[156,1164],[284,281,269],[297,45],[1037,1049]]
theorem simple19 : Fast.qOK 12 [] seed19 (readyFour seed19) 19 proof19 := by decide +kernel
theorem no19 : Fails seed19 := fromReady (by decide +kernel) simple19
#print axioms no19
end Twelve
