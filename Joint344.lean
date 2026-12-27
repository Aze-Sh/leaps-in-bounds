import Simples
import FamilyLists
import ScreenGroup43
import ScreenGroup44
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd344 : Bucket := Quick.dd344
def yy344 : Bucket := [28127,201606495,203706655,73951263,74211359,69495119,74213391,202658103,101998935,171000263,201725275,202658139,202772827,202776923,206848347,202780763,72493467,74475803,138033179,85018059,152126923,202458571,202773835,88457547,202446307,152278115,176432477,42739101,103571741,92619117,203707181,70017837,170148813,35998157,50678221,52513229,111436109,102056805,170988453,171000773,1975225,68035513,68559801,68067769,68068025,1987385,68047673,68571961,202789689,135680825,201741113,135942969,202003257,202527545,202658617,202773305,140120889,206181177,206705465,206836537,1991481,68051769,68576057,202777401,140124985,206185273,206709561,206840633,202785593,202789177,1995321,68055609,68579897,202781241,140128825,206189113,206713401,206844473,202789433,943065,1991641,68051929,1467353,68576217,67527641,1729497,67789785,68314073,1860569,67920857,68445145,1975257,68035545,68559833,1983449,68043737,68568025,35275737,101336025,101860313,35406809,101467097,101991385,1991129,68051417,68575705,35283417,101343705,101867993,35414489,101474777,101999065,1991385,68051673,68575961,71977817,68571993,201741145,72504153,205673305,72635225,206852953,139744089,202658649,205804377,206590809,202773337,206705497,206836569,1991513,68051801,68576089,202777433,206193497,206848857,173556569,210113881,176825689,206852441,202002009,206195289,68579929,202781273,202789465,206721625,206852697,1991577,68051865,68576153,37372825,103564185,103596441,103596697,3824409,5921561,6970137,7494425,7887641,8002329,8014617,202789657,8016665,138040089,140137241,206197529,206721817,74208025,206852889,171578137,8020761,74212121,171590425,8018201,8022297,8018457,138041881,140139033,8024601,74215961,8026137,1975273,68035561,68559849,202777577,135668713,201729001,135930857,201991145,202515433,202646505,84804585,202769385,152699881,202777065,152577769,84812521,202777321,152707817,68572009,201741161,202658665,202773353,206705513,206836585,1991529,68051817,68576105,202777449,143857001,18564457,160515433,9916777,210129257,84853097,152708713,68579945,202781289,202789481,84845161,202777513,84845225,202789673,138040105,11456809,1991625,68051913,68576201,202777545,37372873,170542025,103564233,171459529,171574217,52117961,171590345,74206025,206852937,51104073,40487241,53070153,56740169,53135689,171590537,2011825,35361457,202789681,68572113,1991633,68051921,68576209,68580049,202789713,206721873,206852945,206196305,8018705,169022433,102044641,202773473,202777569,52102113,202781409,202789729,52150625,171578273,171610529,52138657,171610785,202789825,171590593,143009118,210109790,210116958,210113822,203705934,45226390,135472102,68510566,202777446,171000774,88214490,89261018,202658650,202773338,202777434,206848858,210113882,202781274,84845146,89263002,11449370,1815218,18584242,18588338,52138642,210125676,210129708,9903012,9919268,9919364,84845240,202789688,1991640,68051928,68576216,52125912,202789720,206721880,206852952,8018712,202777576,144069480,202789736,210129768,171590600,52138672,8018713,8018697,202789721,135680857,206721881,139613017,202527577,202785625,140133209,169493337,206717785,202789209,206721369,202789737,135680873,202527593,202785641,143869289,152257897,152716649,143872361,144068969,202789225,202785737,171590601,138036169,169493449,171066313,171590089,202789705,206721865,171590473]
theorem iso344 : Span.HOK 12 Fast.src344 dd344 [] := by decide +kernel
theorem smallD344 : Tall.Small dd344 := by
  have a : dd344.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY344 : Tall.Small yy344 := by
  have a : yy344.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan344 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,8,2,1,2,1,1,1,1,1,4,1,2,1,2,2,2,8,1,1,1,2,2,1,2,2,2,4,1,8,8,4,16,16,16,16,16,1,1,1,3,1,1,8,1,8,1,16,16,16,16,16,1,1,1,1,16,16,16,16,1,1,16,16,1,1,16,16,16,1,1,1,3,3,1,3,1,8,16,2,1,1,2,2,1,1,1,1,1,4,4,2,1,1,2,1,1,1,4,4,4,1,1,16,1,1,1,16,1,1,1,1,1,3,1,1,1,8,2,8,1,1,1,1,1,16,2,4,2,4,1,1,16,1,1,1,8,1,1,1,1,4,1,1,4,4,4,4,4,16,4,4,1,16,8,8,1,1,1,1,4,16,1,4,4,4,4,4,4,16,16,4,2,2,2,3,2,1,8,8,2,2,2,2,8,2,8,2,1,8,2,2,2,2,16,2,1,1,1,2,8,8,8,2,16,2,16,1,2,2,16,1,16,2,8,16,1,1,1,1,4,4,1,4,4,4,4,1,2,4,4,4,4,4,4,16,4,8,2,2,1,2,1,2,8,2,16,4,8,8,2,2,4,1,2,4,8,4,4,8,2,4,2,1,1,2,1,4,8,16,2,8,1,1,1,8,1,1,16,16,1,2,1,16,8,8,4,2,2,2,2,2,16,2,1,1,1,4,2,1,1,4,2,2,2,2,4,4])
theorem col344 : Tall.check dd344 (yy344.take 316) 5 plan344 := by decide +kernel
theorem blockx344w2 : Blocked dd344 yy344 5 316 := terminal smallY344 (by decide +kernel) (Tall.checkSound smallD344 _ col344)
def pool344 : ℕ := 0x51d21a4b1494d2582ca692a3a41c951921e4a8690f250748792a3a43c960b21e4b05945a512ca2d2893516948d22b4a44d15a51268ad2c16436960929b4a0594da582ca6d2c52515960b28acb1490d6543486b285a435960b21acb0494d650a4a6b2c52535940b29acb0594d640f4b61207a5b1918dc95828e90f2190ca6d0c16536844b29b430588fa00f4b630c54535862929ac30594d60636c1b041663d820731ec00798f6182ca67050ea2b804badc2025d6c9012e3748c86532c64321b60c6e4a48237456411b92b200dd95902bad068aa4173450ea25a60b192d321855698a886b4c16235a60b09ad30514d68aa407b45420bda518a1e330588d9882ac6cc81323e61590ccb3091393990c2a3cc86215e64302af221895794748782c1653c151d49508c6e4a854752342a3a13a118de0b0b0594d8582c65c231b03e160b11f0b0584f84c2a27c2a1313e103d2d88b12939458a8a6a2c52535160b29a89059cb4482cc7a240e63d100f31e890594f4582ca66221b92b100f5958a8e90e246559292361c949194e4a489a725246179292c54534923625a4a8e90b246368392a3a03c951c21e498b10f25454879223a43c960b11e490598f2481cc79201e63c90576894a0e94ca582ca65250ea2a960b11d4943a89a582ca4d2c16326920b3934a46899a4a1d82d2c86516904ba8b4a64515a42368ad2893156960b11b490598da481cc6d201e636962a09b4b1484da582c26d2c14536960329b490594da523445d2c1622e92871174a4609ba582c43d291a03e960b01f494380fa582847d2c1223e960511f4a0688fa580c47d281623e960b11f490588fa481c47d201e23e903d3c0c91b1c8640f4e43285a5a1941d2d0c81e968640f4d23207a591951d218c91b18c640f4c632a3a131962a298c91b14c658a4a632c4a531942d298ca0e94c640f4a632c16531903d258c81e86c640f0b6320725b190352d8c81696c64074b63262cc29931660cc98b10e644748732416639920731cc80798e658a8a4b2c52525960b292cb058c96482ce4b2c4a4a59605272cb15145655144ab2c86155952c21acb1510d6589486b2c16235920b31ac90398d6403cc6b2c54135962909acb0584d658a0a6b2c44535960a29aca1514d658a8a6b2454535962129ac91494d6580ca6b2416535922525ac90598b6481cc5b201e62d930a30ec98318764438c3b261261d930530ec8869876482cc3b240e61d900f30ec98510f64c1887b221c43d930921ec98290f6443487b241643d920721ec80790f6482c47b240e23d900f11ec90518f64818c7b201c63d920931ec90298f64034c7b240663d920b31ec80598f6481cc7b201e63d900731ecb05948e58a86472c523239625191ca168c8e582c64724167239207391c8079c8e582ca272c16433962a119cb1488ce5894467285a233960b119c90598ce481cc67201e633962a099cb1484ce5894267285a133960b099cb0514ce5824a672c0a533940d299cb0194ce502ca672c16533920b299c90394ce403ca67240ea2b920750dc90588ee481c477201e23b9518a1e2a8c44e94c2a86ca6a4614d190a4e68c15273444a939aa2443cd2163196b0914cb4b0a82da62c611d14612ceaa10957522728c6c1115e32a2e0a5b058552d8228b9691145cb288a2e5a0e8e06c8e0d236452299b60b182db151056d82c42b6c16115b60a28adb018556d462838e614615760a289b91b1a03c848d29e46c601f234340fb091447d8088abe0006ddf
def bias344 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffff9ffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffcffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped344 : pool344 = values yy344 := by decide +kernel
theorem total344 : bias344 = high yy344 := by decide +kernel
theorem count344 : 348=yy344.length := by decide +kernel
def chartx344w1 : Bins := [labels 9 0x10f010e0089001d001a0019001800080001,labels 8 0x12c012001100097006e002b001c001b,labels 1 0x24]
theorem inspectx344w1 : compactInspect dd344 pool344 bias344 348 8018697 318 2 316 5 chartx344w1 := by decide +kernel
theorem blockx344w1 : Blocked dd344 yy344 5 318 := singleStep smallD344 smallY344 shaped344 total344 count344 inspectx344w1 blockx344w2
def chartx344w0 : Bins := [labels 17 0x13b012b012a0129012601250124012301150113010a00f400f30096006500290026,labels 40 0x11800f000ef00ee00eb00e600da00c300be00bb00b900b500b200aa00a6009800970089006e005c005900410039002b0024002300220021001f001d001c001b001a0017000a00060005000400030000,labels 13 0x12c01220120011e01110110010f010e00dc0088004d004b002c]
theorem inspectx344w0 : compactInspect dd344 pool344 bias344 348 135414089 348 2 318 5 chartx344w0 := by decide +kernel
theorem blockx344w0 : Blocked dd344 yy344 5 348 := singleStep smallD344 smallY344 shaped344 total344 count344 inspectx344w0 blockx344w1
theorem thin344 : Thin dd344 yy344 5 := finalRows smallY344 blockx344w0
def omit344 : Bucket := []
def perm344 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,318,319,117,118,320,321,322,119,120,121,122,123,124,125,126,127,128,129,130,131,132,323,324,325,133,326,134,135,136,137,327,328,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,316,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,329,330,199,331,200,201,202,203,204,205,206,207,332,208,209,333,334,210,335,211,336,337,338,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,339,228,340,341,342,229,343,230,231,232,233,344,234,235,345,346,236,347,237,238,239,240,241,242,317,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315]
theorem choice344 : Span.exactList Quick.yy344 omit344 yy344 perm344 := by decide +kernel
theorem limit344 : Span.Limit 12 5 Fast.src344 := by
  apply Span.submit iso344 Quick.cover344 smallY344 choice344 thin344
  simp [omit344]
#print axioms limit344
def dd345 : Bucket := Quick.dd345
def yy345 : Bucket := Quick.yy345
theorem iso345 : Span.HOK 12 Fast.src345 dd345 [] := by decide +kernel
theorem smallD345 : Tall.Small dd345 := by
  have a : dd345.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY345 : Tall.Small yy345 := by
  have a : yy345.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan345 : Tall.Proof := (.done [1,2,2,1,8,1,1,1,2,2,4,2,1,1,1,1,1,4,1,1,4,1,4,4,1,1,4,1,4,4,4,4,4,2,2,2,2,1,3,1,1,1,1,1,1,1,1,2,1,1,2,2,1,1,1,1,2,1,2,1,8,2,1,8,8,8,8,8,8,8,2,2,1,2,2,2,2,1,1,2,2,2,1,2,2,2,2,2,2,1,1,2,2,2,2,1,4,4,1,4,1,3,1,1,1,1,1,2,2,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,4,1,4,8,4,1,1,1,1,4,1,1,1,1,1,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,1,1,4,4,4,4,4,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,16,1,4,4,1,3,1,1,2,1,1,1,1,4,2,1,1,1,1,1,4,4,1,1,2,1,4,1,8,4,8,8,2,4,2,2,4,1,8,1,1,4,1,1,2,1,8,4,1,1,1,8,1,4,1,2,1,1,1,1,4])
theorem col345 : Tall.check dd345 (yy345.take 268) 5 plan345 := by decide +kernel
theorem blockx345w0 : Blocked dd345 yy345 5 268 := terminal smallY345 (by decide +kernel) (Tall.checkSound smallD345 _ col345)
theorem thin345 : Thin dd345 yy345 5 := finalRows smallY345 blockx345w0
theorem limit345 : Span.Limit 12 5 Fast.src345 := Span.submitDirect iso345 Quick.cover345 thin345
#print axioms limit345
def dd346 : Bucket := Quick.dd346
def yy346 : Bucket := Quick.yy346
theorem iso346 : Span.HOK 12 Fast.src346 dd346 [] := by decide +kernel
theorem smallD346 : Tall.Small dd346 := by
  have a : dd346.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY346 : Tall.Small yy346 := by
  have a : yy346.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan346 : Tall.Proof := (.done [16,2,4,8,2,2,1,1,1,8,16,16,2,2,1,4,2,2,2,2,1,2,16,16,16,1,1,8,1,1,1,8,8,4,8,8,8,8,4,4,1,1,4,1,4,4,4,1,4,2,1,1,2,2,1,4,4,4,4,4,4,1,4,8,4,4,4,1,1,1,1,1,3,1,1,1,1,2,4,4,4,2,4,4,1,16,2,2,4,2,4,4,2,4,4,8,8,1,8,2,2,2,2,16,16,16,16,2,2,16,2,8,1,3,2,2,1,2,2,1,8,2,8,2,2,2,1,2,16,4,4,8,2,2,2,2,2,2,1,4,8,2,2,1,8,16,1,16,1,2,2,2,2,2,2,1,2,2,8,2,4,2,1,1,8,16,1,4,1,4,1,4,4,4,1,1,1,1,1,8,2,2,4,1,1,1,1,1,1,1,1,1,8,1,4,1,4,1,4,4,16,8,4,16,8,2,4,4,4,1,16,1,2,2,2,4,2,4,4,1,4,4,4,4,1,4,8,2,2,2,2,4,4,4,1,4,16,16,1,8,4,1,4,4,4,4,1,1,4,4,1,1,1,1,2,1,4,1,1,1,2,1,1,4,1,1,4,1])
theorem col346 : Tall.check dd346 (yy346.take 268) 5 plan346 := by decide +kernel
theorem blockx346w0 : Blocked dd346 yy346 5 268 := terminal smallY346 (by decide +kernel) (Tall.checkSound smallD346 _ col346)
theorem thin346 : Thin dd346 yy346 5 := finalRows smallY346 blockx346w0
theorem limit346 : Span.Limit 12 5 Fast.src346 := Span.submitDirect iso346 Quick.cover346 thin346
#print axioms limit346
def dd347 : Bucket := Quick.dd347
def yy347 : Bucket := Quick.yy347
theorem iso347 : Span.HOK 12 Fast.src347 dd347 [] := by decide +kernel
theorem smallD347 : Tall.Small dd347 := by
  have a : dd347.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY347 : Tall.Small yy347 := by
  have a : yy347.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan347 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,1,1,1,1,4,1,1,1,1,1,1,1,1,4,2,1,8,1,1,1,1,8,1,1,1,1,1,4,1,1,1,2,2,1,1,2,1,4,2,2,1,1,1,1,2,1,1,1,1,1,4,2,2,2,4,2,2,2,4,4,4,2,4,4,2,4,2,2,4,2,2,2,2,2,2,2,2,4,2])
theorem col347 : Tall.check dd347 (yy347.take 96) 5 plan347 := by decide +kernel
theorem blockx347w0 : Blocked dd347 yy347 5 96 := terminal smallY347 (by decide +kernel) (Tall.checkSound smallD347 _ col347)
theorem thin347 : Thin dd347 yy347 5 := finalRows smallY347 blockx347w0
theorem limit347 : Span.Limit 12 5 Fast.src347 := Span.submitDirect iso347 Quick.cover347 thin347
#print axioms limit347
def dd348 : Bucket := Quick.dd348
def yy348 : Bucket := Quick.yy348
theorem iso348 : Span.HOK 12 Fast.src348 dd348 [] := by decide +kernel
theorem smallD348 : Tall.Small dd348 := by
  have a : dd348.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY348 : Tall.Small yy348 := by
  have a : yy348.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan348 : Tall.Proof := (.done [2,2,1,2,2,2,2,1,2,1,1,1,8,4,2,2,2,2,2,2,2,2,2,2,2,2,8,4,16,8,4,4,2,2,2,2,2,2,2,2,1,2,1,3,2,2,1,1,2,2,2,2,2,2,2,1,4,2,1,2,2,2,2,2,2,2,2,2,4,4,4,4,2,2,4,4,2,2,8,4,4,4,16,4,4,2,1,2,2,2,4,4,4,4,1,4,1,2,4,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,3,1,1,2,1,1,1,2,2,1,2,8,2,2,4,8,2,2,8,1,1,2,1,1,1,2,1,8,4,8,2,1,8,2,1,4,8,8,1,1,8,8,1,8,4,1,4,8,1])
theorem col348 : Tall.check dd348 (yy348.take 164) 5 plan348 := by decide +kernel
theorem blockx348w0 : Blocked dd348 yy348 5 164 := terminal smallY348 (by decide +kernel) (Tall.checkSound smallD348 _ col348)
theorem thin348 : Thin dd348 yy348 5 := finalRows smallY348 blockx348w0
theorem limit348 : Span.Limit 12 5 Fast.src348 := Span.submitDirect iso348 Quick.cover348 thin348
#print axioms limit348
def dd349 : Bucket := Quick.dd349
def yy349 : Bucket := Quick.yy349
theorem iso349 : Span.HOK 12 Fast.src349 dd349 [] := by decide +kernel
theorem smallD349 : Tall.Small dd349 := by
  have a : dd349.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY349 : Tall.Small yy349 := by
  have a : yy349.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan349 : Tall.Proof := (.done [16,4,4,1,4,4,16,1,8,4,1,1,1,1,1,1,1,2,4,4,4,4,1,4,1,1,1,4,1,4,1,1,1,1,4,2,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1,1,1,1,1,1,1,1,1,1,1,4,4,4,1,4,1,1,1,1,4,1,1,1,1,1,1,1,4,1,1,1,1,1,8,2,4,4,4,4,4,4,16,1,16,1,1,4,1,16,16,1,1,4,2,8,2,8,1,1,1,8,2,1,4,4,4,16,1,16,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,8,2,2,2,8,16,2,1,1,8,2,2,2,8,2,8,1,2,2,4,2,2,2,2,2,4,2,2,2,1,1,4,2,2,8,8,2,8,2,8,1,16,1,2,1,2,2,2,2,2,2,1,1,1,1,1,1,2,8,2,1,4,4,4,1,8,8,2,2,2,2,2,1,2,2,1,3,2,1,1,1,1,1,1,2,2,2,2,8,2,2,3,16,1,16,16,1,3,2,2,1,2,2,1,1,2,2,1,2,2,8,2,2,1,2,16,1,2,2,4,1,2,2,1,2,10,2,2,2,2,2,2,2,2,8,2,1,2,2,2,2,2,2,8,10,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,3,2,2,1,2,8,2,1,1,1,1,1,1,2,2,1,1,1,2,1,1,1,1,1,2,2,1,1,1,8,1,1])
theorem col349 : Tall.check dd349 (yy349.take 344) 5 plan349 := by decide +kernel
theorem blockx349w0 : Blocked dd349 yy349 5 344 := terminal smallY349 (by decide +kernel) (Tall.checkSound smallD349 _ col349)
theorem thin349 : Thin dd349 yy349 5 := finalRows smallY349 blockx349w0
theorem limit349 : Span.Limit 12 5 Fast.src349 := Span.submitDirect iso349 Quick.cover349 thin349
#print axioms limit349
def dd350 : Bucket := Quick.dd350
def yy350 : Bucket := Quick.yy350
theorem iso350 : Span.HOK 12 Fast.src350 dd350 [] := by decide +kernel
theorem smallD350 : Tall.Small dd350 := by
  have a : dd350.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY350 : Tall.Small yy350 := by
  have a : yy350.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan350 : Tall.Proof := (.done [4,2,4,4,1,1,1,1,1,1,1,2,4,2,4,1,4,1,1,4,4,2,1,1,4,1,2,8,4,4,1,1,4,2,8,4,2,2,2,2,2,2,2,2,2,1,2,1,8,8,2,1,1,8,8,1,3,1,1,1,2,1,2,2,2,1,8,1,8,1,2,4,8,4,2,2,2,1,1,2,2,8,4,4,8,8,2,8,2,2,2,4,2,2,8,2,2,8,2,2,8,1,1,1,2,2,4,2,2,2,4,4,4,8,4,4,4,2,2,4,4,8,8,1,1,1,1,4,4,4,1,1,1,1,1,8,1,1,2,1,4,1,2,2,1,1,8,1,8,2])
theorem col350 : Tall.check dd350 (yy350.take 150) 5 plan350 := by decide +kernel
theorem blockx350w0 : Blocked dd350 yy350 5 150 := terminal smallY350 (by decide +kernel) (Tall.checkSound smallD350 _ col350)
theorem thin350 : Thin dd350 yy350 5 := finalRows smallY350 blockx350w0
theorem limit350 : Span.Limit 12 5 Fast.src350 := Span.submitDirect iso350 Quick.cover350 thin350
#print axioms limit350
def dd351 : Bucket := Quick.dd351
def yy351 : Bucket := Quick.yy351
theorem iso351 : Span.HOK 12 Fast.src351 dd351 [] := by decide +kernel
theorem smallD351 : Tall.Small dd351 := by
  have a : dd351.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY351 : Tall.Small yy351 := by
  have a : yy351.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan351 : Tall.Proof := (.done [1,4,1,1,4,8,1,2,4,2,8,2,4,2,8,4,2,2,4,2,8,1,2,2,2,1,4,2,1,1,1,1,1,1,1,1,1,1,4,1,3,1,2,1,1,1,1,1,1,1,1,1,1,2,1,4,8,8,1,1,1,8,8,1,1,1,2,2,2,1,3,1,2,1,2,1,1,8,1,1,1,2,1,1,1,1,1,1,8,1,1,1,3,1,2,1,2,1,1,1,1,1,1,1,1,2,2,8,1,3,1,1,1,1,1,1,1,1,1,3,1,1,2,1,1,1,1,1,1,2,2,1,8,1,1,1,1,1,2,2,2,2,2,2,2,8,2,2,1,2,1,4,2,1,1,1,1,1,1,1,1,1,8,1,3,1,1,1,1,1,1,1,1,8,1,1,2,1,1,1,1,1,4,4,4,2,2,4,8,4,4,2,2,4,4,4,4,1,3,1,1,1,1,2,1,2,2,1,1,1,1,1,1,2,8,8,1,2,1,1,1,2,1,1,2,4,4,4,2,4,2,4,2,4,4,4,4,1,2,1,1,1,1,2,2,2,2,2,1,1,1,1,2,4,2,2])
theorem col351 : Tall.check dd351 (yy351.take 256) 5 plan351 := by decide +kernel
theorem blockx351w0 : Blocked dd351 yy351 5 256 := terminal smallY351 (by decide +kernel) (Tall.checkSound smallD351 _ col351)
theorem thin351 : Thin dd351 yy351 5 := finalRows smallY351 blockx351w0
theorem limit351 : Span.Limit 12 5 Fast.src351 := Span.submitDirect iso351 Quick.cover351 thin351
#print axioms limit351
def dd352 : Bucket := Quick.dd352
def yy352 : Bucket := Quick.yy352
theorem iso352 : Span.HOK 12 Fast.src352 dd352 [] := by decide +kernel
theorem smallD352 : Tall.Small dd352 := by
  have a : dd352.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY352 : Tall.Small yy352 := by
  have a : yy352.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan352 : Tall.Proof := (.done [4,16,1,1,4,8,8,2,8,16,16,2,2,2,2,2,2,2,2,16,2,2,2,2,1,16,8,9,1,1,8,16,1,1,16,1,1,3,1,1,3,1,1,2,2,2,2,2,2,1,3,1,3,1,1,3,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,2,16,2,2,1,8,1,1,2,1,8,16,1,3,4,1,4,1,2,1,1,1,16,1,2,10,2,2,2,2,2,8,2,1,1,1,2,2,2,2,1,1,2,2,1,2,1,1,2,2,1,2,2,2,2,2,1,1,1,1,2,2,2,2,8,16,16,16,1,8,1,2,1,1,1,1,1,1,4,1,2,1,1,2,4,8,8,8,8,8,8,16,4,8,2,4,4,4,4,8,8,16,2,2,1,4,8,8,1,8,4,4,2,2,4,2,2,2,2,16,2,2,4,4,2,4,8,4,1,4,4,4,1,1,8,8,2,2,2,1,2,2,2,2,8,8,8,1,4,1,4,4,4,4,16,2,1,1,1,1,4,8,8,16,8,8,8,2,2,2,2,8,2,2,1,8,2,2,1,2,2,4,2,8,8,8,8,8,4,8,1])
theorem col352 : Tall.check dd352 (yy352.take 267) 5 plan352 := by decide +kernel
theorem blockx352w0 : Blocked dd352 yy352 5 267 := terminal smallY352 (by decide +kernel) (Tall.checkSound smallD352 _ col352)
theorem thin352 : Thin dd352 yy352 5 := finalRows smallY352 blockx352w0
theorem limit352 : Span.Limit 12 5 Fast.src352 := Span.submitDirect iso352 Quick.cover352 thin352
#print axioms limit352
def dd353 : Bucket := Quick.dd353
def yy353 : Bucket := Quick.yy353
theorem iso353 : Span.HOK 12 Fast.src353 dd353 [] := by decide +kernel
theorem smallD353 : Tall.Small dd353 := by
  have a : dd353.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY353 : Tall.Small yy353 := by
  have a : yy353.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan353 : Tall.Proof := (.done [2,2,2,1,3,1,1,1,2,1,1,2,2,2,2,2,2,1,4,2,2,2,2,2,2,2,2,2,2,1,3,1,1,1,1,2,2,2,1,2,1,16,2,4,2,2,2,2,2,2,18,16,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,2,2,8,1,8,8,1,1,2,16,16,2,8,8,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,4,4,4,1,2,1,4,4,16,16,16,2,2,1,1,16,4,1,4,4,16,2,2,4,8,4,16,4,8,2,2,2,2,8,2,2,2,2,8,2,1,1,8,8,2,16,2,16,16,2,2,2,2,4,8,8,8,8,8,8,4,16,4,4,1,4])
theorem col353 : Tall.check dd353 (yy353.take 165) 5 plan353 := by decide +kernel
theorem blockx353w0 : Blocked dd353 yy353 5 165 := terminal smallY353 (by decide +kernel) (Tall.checkSound smallD353 _ col353)
theorem thin353 : Thin dd353 yy353 5 := finalRows smallY353 blockx353w0
theorem limit353 : Span.Limit 12 5 Fast.src353 := Span.submitDirect iso353 Quick.cover353 thin353
#print axioms limit353
def dd354 : Bucket := Quick.dd354
def yy354 : Bucket := Quick.yy354
theorem iso354 : Span.HOK 12 Fast.src354 dd354 [] := by decide +kernel
theorem smallD354 : Tall.Small dd354 := by
  have a : dd354.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY354 : Tall.Small yy354 := by
  have a : yy354.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan354 : Tall.Proof := (.done [4,4,4,1,1,1,4,1,4,4,1,2,1,1,1,1,1,1,1,4,16,4,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,2,2,1,2,1,4,1,1,2,2,4,8,2,1,16,16,1,8,8,4,4,4,4,4,4,2,8,2,8,8,4,8,2,8,16,1,4,4,4,4,4,4,4,8,8,8,2,2,2,8,4,8,8,8,2,2,4,4,4,2,4,16,4,16,1,2,8,4,8,4,2,4,4,1,1,1,1,1,4,1,1,1,1,4,16,1,16,2,4,2,8,8,8,2,2,16,2,8,2])
theorem col354 : Tall.check dd354 (yy354.take 149) 5 plan354 := by decide +kernel
theorem blockx354w0 : Blocked dd354 yy354 5 149 := terminal smallY354 (by decide +kernel) (Tall.checkSound smallD354 _ col354)
theorem thin354 : Thin dd354 yy354 5 := finalRows smallY354 blockx354w0
theorem limit354 : Span.Limit 12 5 Fast.src354 := Span.submitDirect iso354 Quick.cover354 thin354
#print axioms limit354
def dd355 : Bucket := Quick.dd355
def yy355 : Bucket := [28127,201606495,203706655,74475551,74735647,69495119,74737679,202133815,101474647,170475975,201725275,202133851,202248539,202252635,206324059,202256475,71969179,73951515,138033179,84493771,151602635,201934283,2478923,67982155,6669131,202249547,88457547,7653963,74730059,74760779,201922019,906083,67982179,68010851,88441699,151623267,151753827,152606371,101565251,107529027,176432477,43263389,104096029,92619117,35998157,50678221,52513229,111436109,68592057,202264889,35415001,35152857,35398617,35406809,101467097,101991385,1991129,68051417,68575705,35283417,101343705,101867993,35414489,101474777,101999065,35414745,72110937,210113881,177349977,202264921,206197081,206328153,105990745,176960089,206328409,35414937,37012377,104121241,103859097,104088473,104120729,104120985,74732313,45388569,41444121,45392665,8018201,8022297,7895577,45396505,8026137,202252777,9261929,67982185,75846505,80024425,96797545,143332713,18564457,143345001,151733609,159991145,152716649,9392489,143348073,143544681,202264937,210129257,85377385,159979113,96801385,10867497,11653929,11850537,11981097,104088521,52117961,171590089,6673225,80040777,41009993,106021705,108053321,51628361,41011529,53594441,56740169,53659977,41011785,35427249,35431345,35435185,35414993,104121233,101565281,52150625,171610529,143009118,210109790,210116958,210113822,44702102,10867494,210113882,11973658,9377610,151754338,96801340,45352860,60032924,61867932,85361592,1800760,35283928,52125912,104121240,8026648,9393000,11981608,1860569,34366425,34890713,35414873,35414985,45376329,10838862,1991640,35415000,71680843,73712459,88441675,102024025,70566809,102024089,103072665,104104857,104121113,88441705,96830249,74761033,104121161,104121225]
theorem iso355 : Span.HOK 12 Fast.src355 dd355 [] := by decide +kernel
theorem smallD355 : Tall.Small dd355 := by
  have a : dd355.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY355 : Tall.Small yy355 := by
  have a : yy355.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan355 : Tall.Proof := (.done [2,8,16,2,8,2,16,8,2,1,8,8,8,8,8,16,2,2,2,8,1,1,4,4,16,1,16,4,4,16,1,1,1,1,8,1,1,1,1,1,2,2,2,8,2,2,2,8,8,1,6,2,2,2,2,4,8,8,8,2,2,2,2,2,2,4,4,8,2,8,4,4,4,1,4,2,2,6,2,2,2,2,4,4,2,2,2,2,2,2,2,1,1,1,4,4,8,1,1,1,1,1,1,1,1,1,1,16,4,1,8,4,4,4,16,16,1,1,4,16,4,4,16,2,2,2,2,2,4,4,4,4,2,2,1,1,1,8,8,8,8,2,16,8,16,8,1,4,4,8,8,4,4,2,2,4,4,16,16])
theorem col355 : Tall.check dd355 (yy355.take 159) 5 plan355 := by decide +kernel
theorem blockx355w2 : Blocked dd355 yy355 5 159 := terminal smallY355 (by decide +kernel) (Tall.checkSound smallD355 _ col355)
def pool355 : ℕ := 0xc698712634c34923a61a497160ca4a8b06d2634c31931a41cc98930e64c298732434c39930a61ac95160d2c8c98696445c34b10e31ec00798f6014ac69c2b4634910e31e488718d64428c7b220c63d900e31ec82db4ca011ea6d007a7a1831a61cc0c6d8360434c7b001b7a3828b41dc0ec01e707280f382b4079c2e2891e242e598811e2e940b6b41a6430aad02974c98554332cc86151e64310af3218157910c4abca3a91a118de0b098370d84c69872221c63d110e595888728ec44392762271ca4919964a48d8725246639292271c949189e4a499c30d24ca38692271c349262a9a481974d25474839231b41c931a21e482db44a4169a6520b1d329052e994971449a53122cd2516c16964328b4b03945a511ca2d288b5169047a8b4a46915a53128ad290b4569445a2b4846d15a51162ad25c5036926289b492154da481aa6d208d536960710f481e9e06456964320787a1903d348c81e964645694632278631915a498c91d14c64c698532634c19931a21cc98c30e64c698732234c39910e31ccb131496551864b26514a5962628acb129456581ca2b2a9225596430aac91314d64438c5b261461d930630ec88718764c24c3b260a61d910d30ec9059876481cc3b201e61d930a21ec98310f6443887b221c23d910c31ec88718f6581ca272416a1b935230a68c85273460a939a22549cd2c2a0b698d184745284b3aa84255d33461a198370d0d2312d4690b9463484cb3195160d8c81b86c640d5363006e9b1b024578c8e984964744a4b03a65259517052d81c2a96065c34b206a9a580974d2d8128b9690945cb284a2e5a0e8e06c8d0d23644a299b607182db131056d81c42b6c0e115b60628adb018556d452838e60c6157606289b91d1a03c848d29e474601f238340fb091447d8088abe0006ddf
def bias355 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped355 : pool355 = values yy355 := by decide +kernel
theorem total355 : bias355 = high yy355 := by decide +kernel
theorem count355 : 182=yy355.length := by decide +kernel
def chartx355w1 : Bins := [labels 16 0x80007f007e007d007c007b005a0059005600490048002e0029001200100003,labels 18 0x92008700830074006e006d0068006600650064006300620061002500240023001e0019,labels 14 0x930090008f008d008c008a0046004300300013000f000c000a0007,labels 6 0x9600880075001500140009]
theorem inspectx355w1 : compactInspect dd355 pool355 bias355 182 287560 168 1 159 5 chartx355w1 := by decide +kernel
theorem blockx355w1 : Blocked dd355 yy355 5 168 := singleStep smallD355 smallY355 shaped355 total355 count355 inspectx355w1 blockx355w2
def chartx355w0 : Bins := [labels 26 0x9a009200880087008300750074006d006a006900680067006600650064006300620061005b00490031002500240023001e0019,labels 27 0x9c009800900080005a00590058005700560054004700410040003e003a0038002a001b001200110010000e00060005000400030000,labels 34 0x990096008d008c008b008a0089004600450044003f003d003c003b00390033002f002e002d002c00290028001500140013000d000c000b000a00090008000700020001,labels 6 0x93008f006b0043002b000f]
theorem inspectx355w0 : compactInspect dd355 pool355 bias355 182 67404553 182 1 168 5 chartx355w0 := by decide +kernel
theorem blockx355w0 : Blocked dd355 yy355 5 182 := singleStep smallD355 smallY355 shaped355 total355 count355 inspectx355w0 blockx355w1
theorem thin355 : Thin dd355 yy355 5 := finalRows smallY355 blockx355w0
def omit355 : Bucket := []
def perm355 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,168,169,170,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,159,50,160,161,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,162,171,67,68,69,70,71,72,73,74,75,76,77,172,173,174,78,79,175,80,81,82,83,84,85,176,86,87,88,89,90,91,92,93,94,95,177,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,178,114,163,115,116,117,118,119,164,120,121,179,180,122,123,124,125,126,127,128,181,129,130,131,132,133,134,135,136,137,138,139,140,165,141,142,143,144,145,146,147,148,149,150,151,152,166,153,167,154,155,156,157,158]
theorem choice355 : Span.exactList Quick.yy355 omit355 yy355 perm355 := by decide +kernel
theorem limit355 : Span.Limit 12 5 Fast.src355 := by
  apply Span.submit iso355 Quick.cover355 smallY355 choice355 thin355
  simp [omit355]
#print axioms limit355
end Ribbon
