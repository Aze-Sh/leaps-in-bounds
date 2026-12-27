import FourPool
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def proof20 : Fast.TreeQ := .c [[2626],[75,15],[1604,1548],[2322,306],[2569,525],[645,652],[180,54,1076],[51,39],[45,1037,1068],[1164,1052,1038],[526,534,30],[1300,1328],[3078,1062,1046],[1050,1074,1106]]
theorem simple20 : Fast.qOK 12 [] seed20 (readyFour seed20) 19 proof20 := by decide +kernel
theorem no20 : Fails seed20 := fromReady (by decide +kernel) simple20
def proof21 : Fast.TreeQ := .c [[1604],[2626],[75,27],[2433,401],[147,51],[39,1062,54],[180,432],[297,305,281],[408,284,282],[2322,306],[534,30,1046],[3078,1038],[1049,1050,1052],[1068,1076],[1106,1074],[1300,1328]]
theorem simple21 : Fast.qOK 12 [] seed21 (readyFour seed21) 19 proof21 := by decide +kernel
theorem no21 : Fails seed21 := fromReady (by decide +kernel) simple21
def proof22 : Fast.TreeQ := .c [[960],[2626],[75,99],[354,338],[39,54],[534,278,30],[2322,282],[270,284],[27,1049,1050],[1074,1076],[1300,1052],[1068,1061,1065],[1121,3105]]
theorem simple22 : Fast.qOK 12 [] seed22 (readyFour seed22) 19 proof22 := by decide +kernel
theorem no22 : Fails seed22 := fromReady (by decide +kernel) simple22
def proof23 : Fast.TreeQ := .c [[2626],[354,99],[75,201],[1074,1076],[39,45,1061],[960,705],[904,652,649],[2569,525],[645,141],[1121,3105,1065],[1049,1161,1037],[1068,1548]]
theorem simple23 : Fast.qOK 12 [] seed23 (readyFour seed23) 19 proof23 := by decide +kernel
theorem no23 : Fails seed23 := fromReady (by decide +kernel) simple23
def proof24 : Fast.TreeQ := .c [[2626],[2569,649],[99,354],[75,201],[645,705],[960,904],[1074,54],[1300,284,278],[338,2322,282],[27,1050,30],[534,526],[270,396],[156,652]]
theorem simple24 : Fast.qOK 12 [] seed24 (readyFour seed24) 19 proof24 := by decide +kernel
theorem no24 : Fails seed24 := fromReady (by decide +kernel) simple24
def proof25 : Fast.TreeQ := .c [[39,51,99],[75],[147,177,401],[180,432],[225,353,417,449,480],[297,305],[354],[464,960],[1049,1065,1073],[1061,1068,1076],[1074,1328],[1121,1185,3105],[1440],[2433],[2626]]
theorem simple25 : Fast.qOK 12 [] seed25 (readyFour seed25) 19 proof25 := by decide +kernel
theorem no25 : Fails seed25 := fromReady (by decide +kernel) simple25
def proof26 : Fast.TreeQ := .c [[2626],[75,27],[147,51],[39,1061],[3105,1065,1073],[1068,1052,1076],[180,54],[534,30,278],[270,284,282],[281,1049],[1050,1074],[408,404,402],[1300,1328],[306,338,2322]]
theorem simple26 : Fast.qOK 12 [] seed26 (readyFour seed26) 19 proof26 := by decide +kernel
theorem no26 : Fails seed26 := fromReady (by decide +kernel) simple26
def proof27 : Fast.TreeQ := .c [[75],[2626],[180,1076],[147,51],[39,45,1061],[904,652,649],[2569,525],[645,141],[153,1161,1049],[1074,1328,1073],[3105,1065],[1037,1068,1548]]
theorem simple27 : Fast.qOK 12 [] seed27 (readyFour seed27) 19 proof27 := by decide +kernel
theorem no27 : Fails seed27 := fromReady (by decide +kernel) simple27
def proof28 : Fast.TreeQ := .c [[2626],[75,27,15],[147,51],[338,2322,306],[534,526],[645,649,525],[2569],[1050,1049],[1161,1037,1065],[1548,1068],[45,39,1061],[3105,1073],[54,1074,1076],[1328]]
theorem simple28 : Fast.qOK 12 [] seed28 (readyFour seed28) 19 proof28 := by decide +kernel
theorem no28 : Fails seed28 := fromReady (by decide +kernel) simple28
def proof29 : Fast.TreeQ := .c [[27,30,282,1050],[51,54,306,1074],[75],[147,153],[156,180,404],[270,278,284],[281,408],[338,402,2322],[396,652,904],[526,534],[645,649],[1300,1328],[2569],[2626]]
theorem simple29 : Fast.qOK 12 [] seed29 (readyFour seed29) 19 proof29 := by decide +kernel
theorem no29 : Fails seed29 := fromReady (by decide +kernel) simple29
def proof30 : Fast.TreeQ := .c [[2626],[2569,649],[75,99],[180,432,177],[354,353,480],[652,904],[1074,51],[147,153,401],[305,1328],[1440,417],[464,960,449],[2433,389,393],[201,225,705],[645,673]]
theorem simple30 : Fast.qOK 12 [] seed30 (readyFour seed30) 19 proof30 := by decide +kernel
theorem no30 : Fails seed30 := fromReady (by decide +kernel) simple30
def proof31 : Fast.TreeQ := .c [[2569],[2626],[75,99],[180,54],[51,1074,306],[1050,30],[270,526],[534,278],[652,645],[1300,1328],[1440,480],[960,705],[673,225],[353,354],[338,2322]]
theorem simple31 : Fast.qOK 12 [] seed31 (readyFour seed31) 19 proof31 := by decide +kernel
theorem no31 : Fails seed31 := fromReady (by decide +kernel) simple31
def proof32 : Fast.TreeQ := .c [[2626],[526,534],[2569,649],[645,673,705],[960,449,480],[2433,417],[1440,1328],[201,75],[1050,27],[147,177,51],[54,1074,306],[305,353],[225,99],[354,338],[2322]]
theorem simple32 : Fast.qOK 12 [] seed32 (readyFour seed32) 19 proof32 := by decide +kernel
theorem no32 : Fails seed32 := fromReady (by decide +kernel) simple32
def proof33 : Fast.TreeQ := .c [[2569,649],[904,652],[1074,1106,1122],[2626,582,706],[3078,1094,1158],[1412,452,1220],[1604,708],[960,705],[645,646,135],[75,99,195],[201,204],[354,102],[228,1248],[1217,1218],[198,210,450]]
theorem simple33 : Fast.qOK 12 [] seed33 (readyFour seed33) 19 proof33 := by decide +kernel
theorem no33 : Fails seed33 := fromReady (by decide +kernel) simple33
def proof34 : Fast.TreeQ := .c [[2569,649],[904,396],[1412,1300],[3078,1046],[156,30,284],[54,278],[270,282],[2322,338],[27,75],[201,1217],[1248,1122],[99,354],[1050,1074,1106]]
theorem simple34 : Fast.qOK 12 [] seed34 (readyFour seed34) 19 proof34 := by decide +kernel
theorem no34 : Fails seed34 := fromReady (by decide +kernel) simple34
def proof35 : Fast.TreeQ := .c [[75],[180],[1328,1074],[51,147],[153,649],[2569],[904,652],[1412,1158,1220],[3078,1094],[204,708,198],[1604,582],[102,1122],[2626,706],[135,645,646],[210,1106,1218]]
theorem simple35 : Fast.qOK 12 [] seed35 (readyFour seed35) 19 proof35 := by decide +kernel
theorem no35 : Fails seed35 := fromReady (by decide +kernel) simple35
def proof36 : Fast.TreeQ := .c [[2569,649],[75,27],[1328,306,1074],[2322,338],[51,147],[1050,1106,1046],[54,534],[2626,706,582],[210,1218,198],[526,78],[326,102,1094],[1122],[3078,1158],[135,645,646],[708,1220,1604]]
theorem simple36 : Fast.qOK 12 [] seed36 (readyFour seed36) 19 proof36 := by decide +kernel
theorem no36 : Fails seed36 := fromReady (by decide +kernel) simple36
def proof37 : Fast.TreeQ := .c [[75,27],[2569,649],[3078,1046],[904,396,408],[1122,1106,1074],[1050,30,282],[270,284,278],[281,153],[147,51],[54,180],[156,404],[1412,1300],[1328,306],[338,402,2322]]
theorem simple37 : Fast.qOK 12 [] seed37 (readyFour seed37) 19 proof37 := by decide +kernel
theorem no37 : Fails seed37 := fromReady (by decide +kernel) simple37
def proof38 : Fast.TreeQ := .c [[3078],[2569,649],[904,393],[75,201],[180,432,177],[153,147,401],[464,449,480],[673,225,417],[1217,1248],[2433,389],[1412,1440],[1106,1074,1122],[1328,305],[51,99],[353,354]]
theorem simple38 : Fast.qOK 12 [] seed38 (readyFour seed38) 19 proof38 := by decide +kernel
theorem no38 : Fails seed38 := fromReady (by decide +kernel) simple38
def proof39 : Fast.TreeQ := .c [[2569],[75,99],[180,54],[673,225],[1217,1248],[3078,1046],[51,1074,306],[270,30,278],[1050,1106],[1122,354],[338,2322],[353,480],[1300,1328],[1412,1440]]
theorem simple39 : Fast.qOK 12 [] seed39 (readyFour seed39) 19 proof39 := by decide +kernel
theorem no39 : Fails seed39 := fromReady (by decide +kernel) simple39
#print axioms no39
end Twelve
