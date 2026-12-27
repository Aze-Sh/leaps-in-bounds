import Simples
import FamilyLists
import ScreenGroup14
import ScreenGroup15
import ScreenGroup16
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd117 : Bucket := Quick.dd117
def yy117 : Bucket := Quick.yy117
theorem iso117 : Span.HOK 12 Fast.src117 dd117 [] := by decide +kernel
theorem smallD117 : Tall.Small dd117 := by
  have a : dd117.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY117 : Tall.Small yy117 := by
  have a : yy117.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan117 : Tall.Proof := (.done [4,1,8,8,8,2,8,8,8,8,8,2,8,8,8,8,1,2,2,8,8,2,2,8,8,4,8,8,8,8,1,4,4,8,8,8,8,1,8,8,8,8,1,8,1,8,4,4,4,1,1,1,1,1,4,16,2,2,2,2,2,16,16,16,2,2,2,2,16,2,2,2,2,2,2,2,4,1,4,4,1,1,4,1,8,1,1,1,1,2,4,16,8,8,2,2,2,2,2,2,8,4,2,2,4,2,2,2,2,4,2,2,2,2,2])
theorem col117 : Tall.check dd117 (yy117.take 115) 5 plan117 := by decide +kernel
theorem blockx117w0 : Blocked dd117 yy117 5 115 := terminal smallY117 (by decide +kernel) (Tall.checkSound smallD117 _ col117)
theorem thin117 : Thin dd117 yy117 5 := finalRows smallY117 blockx117w0
theorem limit117 : Span.Limit 12 5 Fast.src117 := Span.submitDirect iso117 Quick.cover117 thin117
#print axioms limit117
def dd118 : Bucket := Quick.dd118
def yy118 : Bucket := Quick.yy118
theorem iso118 : Span.HOK 12 Fast.src118 dd118 [] := by decide +kernel
theorem smallD118 : Tall.Small dd118 := by
  have a : dd118.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY118 : Tall.Small yy118 := by
  have a : yy118.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan118 : Tall.Proof := (.done [8,8,12,8,4,4,4,16,8,8,8,4,8,4,8,8,8,8,4,16,4,4,4,16,4,1,1,1,1,1,1,1,2,1,2,2,4,16,2,2,4,2,1,4,4,4,4,4,4,4,4,4,4,4,4,2,6,2,4,2,2,2,4,2,2,4,4,16,4,16,1,4,4,1,4,4,2,2,2,4,20,4,4,4,4,4,4,4,4,4,4,4,2,4,4,1,1,1,1,4,1,1,4,4,1,4,1,8,8,8,1,2,8,8,2,2,2,8,2,2,1,2,2,2,2,2,2,2,4,4,2,2,2,2,2,2,2,4,2,1,2,8,1,8,1,1,8,4,1,1,2,4,4,1,8,1,1,8,8,2,2,1,8,1,2,2,2,1,8])
theorem col118 : Tall.check dd118 (yy118.take 169) 5 plan118 := by decide +kernel
theorem blockx118w0 : Blocked dd118 yy118 5 169 := terminal smallY118 (by decide +kernel) (Tall.checkSound smallD118 _ col118)
theorem thin118 : Thin dd118 yy118 5 := finalRows smallY118 blockx118w0
theorem limit118 : Span.Limit 12 5 Fast.src118 := Span.submitDirect iso118 Quick.cover118 thin118
#print axioms limit118
def dd119 : Bucket := Quick.dd119
def yy119 : Bucket := [68371119,68341935,5476527,72519855,72581295,201465391,138614319,205657647,205719087,68373039,77808687,211960879,212010031,202019471,72536207,206213263,80920719,7427343,141579535,141628687,201989647,13846031,80954895,80823823,72582671,80938511,206213647,80953871,76735503,80921615,80954383,80970767,68341991,136468071,203445863,203560551,69620327,203575911,203706983,69652583,205659687,203723591,141628743,212010567,69653063,11772999,80970823,207640327,136467579,136977467,5465179,68341995,36753643,101765355,102813931,101863659,36880619,101892331,102940907,100816491,167925355,201479787,203576427,102941803,170956907,101896299,106074219,175149163,101325483,68373163,101862059,101925547,40997035,106135723,201989675,170563627,36803019,168868043,141628747,175117643,175182155,101893707,106058827,175133771,72541259,13870155,47359051,114467915,80913483,106079307,110273611,113419339,114336843,114435147,106087499,80970827,114459723,106090571,47423563,114466891,114524235,40980875,53563787,55660939,51563147,85150347,52071051,169392267,114475147,175133963,106087947,80954891,114443787,114508299,80929803,114467851,114476043,203443827,203572851,207625331,203576435,203574835,206244403,206183475,36884707,101896419,102944995,102913635,170022499,203576931,175151203,6002851,141367843,114467907,175159363,9660477,139089053,101925549,101896365,39030957,106074285,106135725,36933933,1755021,35309453,35178381,35293069,5461389,38950285,35308941,39014797,177751693,101372557,106058893,47367309,114476173,80921741,106087565,110281869,113427597,114345101,114443405,114459789,106090637,114475149,172119821,175133965,114508301,114476045,2504053,203703925,2520181,69620853,203707509,69624949,2520373,5981589,18564501,22627733,141313813,97077781,101109989,101896421,102027493,33961829,69605221,101062501,102897509,101066597,69641573,101098853,102933861,170022501,203708005,69657701,69657893,101099333,52053893,106059141,101634693,114476165,101623557,151670425,170546329,102941929,101896425,36934089,114467913,52085641,52087433,114476169,102913265,38155633,101663409,175159393,211964974,80924814,80954894,203576934,141332602,85150378,169392330,177778890,114467914,114479242,101634700,114447500,114476172,114479244,69657716,101623620,36328696,36357368,34525432,170546296,52086968,55943352,170546392,35436776,101634280,177780936,52087688,101634288,3330283,69390571,102945002,3068152,36360440,35276685,168449677,35309197,35309325,101340841,35309449,52053897,35309452,101602920,206181903,206210575,206183943,206181931,206179891,206243379,206183971,100847851,36868331,101880043,102928619,35297451,101896363,36933803,39030955,106074283,101896395,36933835,168467083,106090635,201477679,72533519,72566287,76760591,79906319,80889359,69359207,203572839,68347463,80954887,100816557,101340813,101369485,101893773,110249613,106087949,80954893,114443789,67528309,69617269,203572853,84625045,206196245,69621349,101078629,102913637,69621541,101078821,102913829,68085509,101631749,201479727,203576367,205673999,203576935,201479783,203576423,203576871,203576903,202004109,206197901,206198285,203576437,206197909,203576933,34787563,101896427,36884714,101896426,34260877,34785165,35308429,35309445,101369733,101894021,101110661,101630853,52085637,102913131,170021995,36884587,102944875,36884651,102944939,36917419,36884781,36917549,170022009,36328633,170546233,36884715,35836139,102945003,36851947,102912235,36884683,102944971,36917451,35804409,170022105,102913257,36884713,102945001]
theorem iso119 : Span.HOK 12 Fast.src119 dd119 [] := by decide +kernel
theorem smallD119 : Tall.Small dd119 := by
  have a : dd119.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY119 : Tall.Small yy119 := by
  have a : yy119.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan119 : Tall.Proof := (.done [2,2,2,2,2,2,1,2,1,2,2,2,2,2,2,2,2,8,8,8,2,1,3,2,2,2,2,2,2,1,2,2,2,8,8,8,8,8,8,2,2,8,8,1,2,2,2,8,8,8,1,2,4,4,4,2,2,2,2,2,8,2,2,2,4,2,2,8,2,2,2,2,2,2,2,8,8,4,8,8,8,2,2,8,2,2,2,6,2,2,2,16,2,2,2,2,2,2,2,2,2,8,8,4,2,2,4,4,2,8,1,1,1,2,2,2,2,1,1,8,8,1,2,4,2,2,2,2,8,8,8,4,8,2,8,1,1,2,4,2,2,2,2,1,3,1,1,4,4,16,4,1,16,2,16,3,1,2,16,1,2,1,2,2,2,1,8,2,1,8,1,8,8,8,16,8,1,1,1,1,1,16,4,4,8,8,8,16,16,16,16,16,8,8,16,16,16,1,16,4,1,1,1,1,16,4,4,2,4,4,2,1,8,1,8,2,2,2,8,8,2,4,4,2,2,4,1,1,2,16,16,4,16,4,4,4,4,4,4,4,4,4,4])
theorem col119 : Tall.check dd119 (yy119.take 243) 5 plan119 := by decide +kernel
theorem blockx119w10 : Blocked dd119 yy119 5 243 := terminal smallY119 (by decide +kernel) (Tall.checkSound smallD119 _ col119)
def pool119 : ℕ := 0x311687488cb43a4c44a9d2a2254d91112a7c88cd432cc45a196232d0cb311287588c943acc45a1d6222d0eb1196875a8a950e4454a972a225479119a89688cb44b4466a156622d0ab1196855988b41ac465a0d6a22546b3112a358c6b0e14c1d870a606d38530963c2982b1e144358f0a21ac38d10963c6882b1e34c25a1d4232d0ea3096875884b43ad844accac4a54956112a3ab1295835894a91ac0a568d6112b23b089589d844a8cec0256676112b33b109583d844a85ec02562f3076382903b9c14c44ae4a60657252132b9298895994c0cacca4265665625270a942d1a558448cea4264675203333a9b4918349a68c1a652c60d3492346984b1a34c158d1a60a568d3012b56934d181c825cc8ec2246672112b339349183c9868c1e493460f229a307914b183d8049c5e652d08b5054d4588ce432cc25a19665290ab129c85588ce42acc25a15621a98ab3114875984a43ac46521d6602d0eb6250f11b12c18cd8941c66c4a162b6250f03b12a183d8942c1e60e566810d63c60c691e244358f1260a56a910d6386886b1a35414ad1a21a478d115687c00bb43e0c45a1d4422d0eb0196875983b43c06359710a98b8c830768740872e3a1454a9b0355a0b818d645c28a951e041da1f022ac4f81152a7c183a9d1084dc8e86d2d08c36962461b495230c1da5186d2d08a36952252a62c32943171945134aaa436483d308959989a68c1c4d2d08e6512a1729c2e184c1e856224635713112a789b4b1224635951231ac389369522488ce4724c25a1d2622c4e95152a4ca4293a64c1d4e0a6d2c4853076942994956146348f0a606a7452137292909b9195848accaa22566531152b2981a959484d4aca60627653110bb298185d9484c2eca206376530a6872984b4394c0da1ca5c94a15436238a856516542368b2a05b45950133a9a909991d5848a8ea42654750133a3ab09119d404c6aea6d2c40d369a106a9c15435484ae1a6d2c08d32968469b4a1234da4891a6d0c48d36162469a4b1234ca5891a4d2c48d36962468b4b1234ca4a91a60ad28d54c2346894d46344358b1a252558d029aac6886a1e344318f1a21ac78d00d63c688ce44b4ca7015a65290ad129c856984b42b4c26855a84a549d049b41ea9c2e10cda5488686d1a2302dcc51a9c2618d844acc6a2256633112b31988b438cc25a1c6232d0e36250e19b12c28cd8449c66c2254736300e39b08919cd8409ce66d2c40b3695205934b902cda684166d2460b269a305994b182d4e0aa166d2c08b50c5c458c6a2a2ca269516312ca8b1a8a8c58cc5462c4e2a3166d3804b36950258b4e812cca5a0966d2844b269c225994b112cda448966d0a44b36152259a4a912cca548964d2a44b36952258b4a912c1a74896452e44b5382a259949512cc258c96a71114b5380aa5a1c4552d421719623191cb5154c15b02878acca7015627190ab309a15598492aac826955660a1aab5384835994a41acc25a0d6a30986b3116235b08951ad804acd6a02566b3012b35988b03acc2581d6232c0eb3092875988343acc21a1d6230d0eb2096875814d916d0543876822547b6302b83934e111c167488e426d2476518323a1c4551d849268ec421e272136833b091499d844a4ce42652676110b33b081599d044acce412d0e7269c207934d103c9a5881e492e40f269a107b12a483c9a60c1e453860f268a307934d183c1a68c1ec0a1e0f4388a87a1c1543c0e2aa1e4d2c08f6254847914b423d815251eca3042f6512217928d10bc826945ec43062f6210b17a10c58bd8043c5e45380af2294857814e42bc825a15e41342af
def bias119 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped119 : pool119 = values yy119 := by decide +kernel
theorem total119 : bias119 = high yy119 := by decide +kernel
theorem count119 : 360=yy119.length := by decide +kernel
def chartx119w9 : Bins := [labels 29 0xd900c500b400b300b200b100b000a800a70097008700790070006f006e0067002a001e001d001b001a00190018001700160015001400080006,labels 13 0xbc0084007b007a00770071004a002f00280016000900070005,labels 14 0xe600c900c400860085007400730072006b005c002e0029001f001c]
theorem inspectx119w9 : compactInspect dd119 pool119 bias119 360 2281704 248 2 243 5 chartx119w9 := by decide +kernel
theorem blockx119w9 : Blocked dd119 yy119 5 248 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w9 blockx119w10
def chartx119w8 : Bins := [labels 43 0xf000ee00ec00de00dd00cf00ce00b800b500a300960093008c0086008500830082007d0073006b00670063005d005c00590057005600540050004f004e004d004c00430040003a00370035003400f3000f00030002,labels 43 0xe400e000df00d800d700a400a2009c008d008b0087007e007a0072006c0064006200610060005f005b005a005800570055004900480041003e00380033002d002b0020001f001e001d001c00170010000b000a0004,labels 26 0xdb00d400b400b300b200af00ad00ac00ab0084007b00790078007700760075006600650031002f002a001300120011000e000c,labels 43 0xe500f500da00d600cd00c400c300c200c100bf00be00bd00bc00bb00ba00b900b700b600ae00aa00a9008e008a0081007c00420039003600f400320030002e002c0029002800270026002500240023002200210001]
theorem inspectx119w8 : compactInspect dd119 pool119 bias119 360 34227720 257 1 248 5 chartx119w8 := by decide +kernel
theorem blockx119w8 : Blocked dd119 yy119 5 257 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w8 blockx119w9
def chartx119w7 : Bins := [labels 20 0xf100eb00f700e900f600e800e700ff00dc00ce00b2009e009a009600940093008e008b00890087,labels 29 0xf000ee00ec00de00dd00f500d600d400cd00b700b600b500a6008a008600820067006600650050004d004c0048004300400036003500340011,labels 15 0xe500d300cc00c300c200bf00be00bd00af00ae00ac00ab00a900290026]
theorem inspectx119w7 : compactInspect dd119 pool119 bias119 360 206177795 264 2 257 5 chartx119w7 := by decide +kernel
theorem blockx119w7 : Blocked dd119 yy119 5 264 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w7 blockx119w8
def chartx119w6 : Bins := [labels 15 0x10000ea00e500db00c200c100bf00be00bd00bc00ae00ad00aa00a60075,labels 14 0xd900d500c900c800c500b400b300b200b100b000a7009700870017,labels 5 0xec00e600df00c400c3]
theorem inspectx119w6 : compactInspect dd119 pool119 bias119 360 33722507 277 2 264 5 chartx119w6 := by decide +kernel
theorem blockx119w6 : Blocked dd119 yy119 5 277 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w6 blockx119w7
def chartx119w5 : Bins := [labels 50 0xf200f100f000ef00ee00ed00ec00eb00f700e900f600e800e700e400e000df00de00dd00dc00f500d800cf00ce00b7008e008c008b0083007b006a0063005d005a005900570112004d0110010f010e010c0042010b010a010900360035000f00030002,labels 30 0xbf00be00bd00b400a2008d00850082007a00770073006400620060005f005c005b005800570055004b00490044002e002d0029001f0013000c0004,labels 21 0xea00d400b200a900a60084006d00670066006500530050004f004e004c00480031002a002600120011,labels 9 0xdb00d60086006b01130056004300400034]
theorem inspectx119w5 : compactInspect dd119 pool119 bias119 360 67257861 308 1 277 5 chartx119w5 := by decide +kernel
theorem blockx119w5 : Blocked dd119 yy119 5 308 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w5 blockx119w6
def chartx119w4 : Bins := [labels 21 0xf100eb00e800ff00dc00cf00b400b200a200920091008d00850073006a0060005d0059005700490004,labels 25 0xec00e600df00c900c400bf00be00bd00bc006400630062005f005c005b005a0058005700560055002e002d001f00190018,labels 16 0xf000ee00de00dd00db00d6008600840082006b0050004d004c004800430040]
theorem inspectx119w4 : compactInspect dd119 pool119 bias119 360 201479173 322 2 308 5 chartx119w4 := by decide +kernel
theorem blockx119w4 : Blocked dd119 yy119 5 322 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w4 blockx119w5
def chartx119w3 : Bins := [labels 11 0xc9013200b4012b00b3012a00b20125008401020017,labels 5 0xe600c400bc0097005c]
theorem inspectx119w3 : compactInspect dd119 pool119 bias119 360 34787562 326 2 322 5 chartx119w3 := by decide +kernel
theorem blockx119w3 : Blocked dd119 yy119 5 326 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w3 blockx119w4
def chartx119w2 : Bins := [labels 30 0xe500b400850107007b010601050077006300620060005f005d005c005b00590058005700550104004a0042002e002d002a0022001f00170013000c,labels 32 0xf000ee00ec00df00de00dd00d600cf0086008300820073006b005a0057005600530050004f004e0112004d004901100048010f010e010c0043010b010a0109,labels 15 0x10000ed00ea00e700db00d700c100ad00aa0084007a0075004000310026,labels 2 0x64004b]
theorem inspectx119w2 : compactInspect dd119 pool119 bias119 360 33735557 335 1 326 5 chartx119w2 := by decide +kernel
theorem blockx119w2 : Blocked dd119 yy119 5 335 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w2 blockx119w3
def chartx119w1 : Bins := [labels 25 0xf100f000ee00ec00e600df00de00dd00cf00c900c4008600850073006b006a00630062005d005b005a005900570056004d,labels 25 0xe300dc00d900b400b200a200a00092007a010601050060005f005c005800570055002e002d002b001f0019010200180017,labels 10 0xe500be00bd00bc00b300aa00910075002a0029,labels 3 0xff00970064]
theorem inspectx119w1 : compactInspect dd119 pool119 bias119 360 35803177 347 1 335 5 chartx119w1 := by decide +kernel
theorem blockx119w1 : Blocked dd119 yy119 5 347 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w1 blockx119w2
def chartx119w0 : Bins := [labels 13 0xe600c900b400a000970091010601050073006b001f01020018,labels 9 0xec00d900b300b20084007a001900170008]
theorem inspectx119w0 : compactInspect dd119 pool119 bias119 360 35803337 360 2 347 5 chartx119w0 := by decide +kernel
theorem blockx119w0 : Blocked dd119 yy119 5 360 := singleStep smallD119 smallY119 shaped119 total119 count119 inspectx119w0 blockx119w1
theorem thin119 : Thin dd119 yy119 5 := finalRows smallY119 blockx119w0
def omit119 : Bucket := []
def perm119 : Bucket := [0,1,2,3,4,5,277,308,6,7,8,9,309,10,11,12,13,14,15,16,17,18,19,20,310,257,278,21,22,279,280,281,23,282,24,258,25,26,27,28,29,30,31,32,283,311,33,312,34,35,284,36,37,38,313,39,40,314,41,42,315,285,43,44,45,46,47,259,286,48,49,50,243,347,322,323,51,348,349,244,264,52,53,54,350,55,351,265,266,267,56,57,58,59,60,61,335,336,62,63,64,337,65,338,66,67,68,69,70,71,268,339,269,340,341,270,271,72,272,73,74,260,75,76,77,352,273,353,354,274,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,275,104,105,106,107,276,108,109,110,111,112,113,114,115,116,117,118,119,120,121,261,262,122,123,124,125,126,127,128,129,130,131,263,132,133,134,135,136,287,137,138,139,140,141,342,343,142,143,144,326,327,145,248,146,328,147,148,149,150,288,249,316,250,289,290,291,151,152,317,153,154,155,156,157,158,159,160,161,162,163,164,165,251,166,318,292,293,294,167,168,169,295,296,297,170,171,172,319,173,174,175,176,177,178,298,320,179,299,180,181,182,183,184,185,186,187,188,189,190,191,300,301,302,192,321,193,194,303,304,305,195,196,329,330,331,197,332,333,334,198,199,200,306,201,307,355,344,345,346,356,202,203,357,204,358,205,359,252,206,207,253,254,208,209,210,211,212,213,214,215,216,217,218,219,324,325,245,220,221,222,223,224,255,225,226,227,228,229,230,231,232,246,233,247,234,235,236,237,238,239,256,240,241,242]
theorem choice119 : Span.exactList Quick.yy119 omit119 yy119 perm119 := by decide +kernel
theorem limit119 : Span.Limit 12 5 Fast.src119 := by
  apply Span.submit iso119 Quick.cover119 smallY119 choice119 thin119
  simp [omit119]
#print axioms limit119
def dd120 : Bucket := Quick.dd120
def yy120 : Bucket := Quick.yy120
theorem iso120 : Span.HOK 12 Fast.src120 dd120 [] := by decide +kernel
theorem smallD120 : Tall.Small dd120 := by
  have a : dd120.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY120 : Tall.Small yy120 := by
  have a : yy120.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan120 : Tall.Proof := (.done [4,16,4,16,8,8,16,4,4,8,16,8,1,8,2,4,4,4,12,16,4,4,4,16,4,4,8,4,4,4,4,16,16,4,4,16,4,4,8,8,8,4,4,4,4,4,4,4,4,4,4,2,2,8,2,2,2,4,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,8,2,2,2,2,16,16,2,16,16,16,4,4,8,8,2,4,2,16,1,3,1,2,16,2,1,1,1,16,16,1,2,2,1,1,1,1,1,4,1,16,16,16,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem col120 : Tall.check dd120 (yy120.take 139) 5 plan120 := by decide +kernel
theorem blockx120w0 : Blocked dd120 yy120 5 139 := terminal smallY120 (by decide +kernel) (Tall.checkSound smallD120 _ col120)
theorem thin120 : Thin dd120 yy120 5 := finalRows smallY120 blockx120w0
theorem limit120 : Span.Limit 12 5 Fast.src120 := Span.submitDirect iso120 Quick.cover120 thin120
#print axioms limit120
def dd121 : Bucket := Quick.dd121
def yy121 : Bucket := Quick.yy121
theorem iso121 : Span.HOK 12 Fast.src121 dd121 [] := by decide +kernel
theorem smallD121 : Tall.Small dd121 := by
  have a : dd121.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY121 : Tall.Small yy121 := by
  have a : yy121.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan121 : Tall.Proof := (.done [1,1,4,4,4,4,4,4,4,4,4,4,4,8,8,16,1,4,2,2,4,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,1,3,1,1,8,1,1,1,1,1,1,8,1,1,8,8,4,4,2,2,1,1,1,1,1,1,4,1,1,2,2,8,1,1,1,4,8,8,8,1,1,1,1,2,2,1,1,1,2,1,1,8,1,1,8,1,1,1,8,2,4,2,2,2,2,4,2,2,1,8,1,2,8,2,8,2,2,2,2,1,1,2,1,2,1,1,1,1,8,1,2,2,2,4,4,4,4,2,1,1,1,1,1,8,4,2,8,1,1,1,1,1,2,2])
theorem col121 : Tall.check dd121 (yy121.take 151) 5 plan121 := by decide +kernel
theorem blockx121w0 : Blocked dd121 yy121 5 151 := terminal smallY121 (by decide +kernel) (Tall.checkSound smallD121 _ col121)
theorem thin121 : Thin dd121 yy121 5 := finalRows smallY121 blockx121w0
theorem limit121 : Span.Limit 12 5 Fast.src121 := Span.submitDirect iso121 Quick.cover121 thin121
#print axioms limit121
def dd122 : Bucket := Quick.dd122
def yy122 : Bucket := Quick.yy122
theorem iso122 : Span.HOK 12 Fast.src122 dd122 [] := by decide +kernel
theorem smallD122 : Tall.Small dd122 := by
  have a : dd122.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY122 : Tall.Small yy122 := by
  have a : yy122.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan122 : Tall.Proof := (.done [1,8,1,1,4,2,2,1,2,2,2,2,2,2,8,2,4,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,4,8,2,2,2,2,1,2,2,2,2,1,1,1,2,2,2,2,4,4,4,2,2,1,1,1,8,1,1,1,2,2,4,2,2,1,8,1,1,1,1,8,4,1,1,1,4,1,1,4,4,4,8,1,4,1,1,1,2,4])
theorem col122 : Tall.check dd122 (yy122.take 99) 5 plan122 := by decide +kernel
theorem blockx122w0 : Blocked dd122 yy122 5 99 := terminal smallY122 (by decide +kernel) (Tall.checkSound smallD122 _ col122)
theorem thin122 : Thin dd122 yy122 5 := finalRows smallY122 blockx122w0
theorem limit122 : Span.Limit 12 5 Fast.src122 := Span.submitDirect iso122 Quick.cover122 thin122
#print axioms limit122
def dd123 : Bucket := Quick.dd123
def yy123 : Bucket := Quick.yy123
theorem iso123 : Span.HOK 12 Fast.src123 dd123 [] := by decide +kernel
theorem smallD123 : Tall.Small dd123 := by
  have a : dd123.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY123 : Tall.Small yy123 := by
  have a : yy123.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan123 : Tall.Proof := (.done [1,1,1,1,1,1,1,4,1,1,4,1,1,4,8,8,2,4,1,4,1,4,4,1,4,1,2,8,4,8,4,2,2,2,1,1,1,2,2,2,1,2,2,2,2,2,2,8,4,2,2,2,2,2,2,2,2,1,2,2,2,2,3,2,2,1,2,2,1,1,1,2,2,1,4,4,4,4,2,1,1,1,1,1,1,1,1,2])
theorem col123 : Tall.check dd123 (yy123.take 88) 5 plan123 := by decide +kernel
theorem blockx123w0 : Blocked dd123 yy123 5 88 := terminal smallY123 (by decide +kernel) (Tall.checkSound smallD123 _ col123)
theorem thin123 : Thin dd123 yy123 5 := finalRows smallY123 blockx123w0
theorem limit123 : Span.Limit 12 5 Fast.src123 := Span.submitDirect iso123 Quick.cover123 thin123
#print axioms limit123
def dd124 : Bucket := Quick.dd124
def yy124 : Bucket := Quick.yy124
theorem iso124 : Span.HOK 12 Fast.src124 dd124 [] := by decide +kernel
theorem smallD124 : Tall.Small dd124 := by
  have a : dd124.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY124 : Tall.Small yy124 := by
  have a : yy124.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan124 : Tall.Proof := (.done [1,1,4,4,2,6,2,4,2,4,2,2,2,1,4,4,2,4,4,4,4,4,4,4,4,1,1,1,4,1,4,4,4,4,4,4,1,3,1,1,1,1,1,1,1,2,2,2,1,1,1,8,1,2,1,2,1,1,2,1,2,1,4,1,4,4,1,4,4,4,1,2,1,2,4,4,4,1,4,4,4,4,2,2,1,8,8,2,8,1,8,2,2,2,1,1,2,4,1])
theorem col124 : Tall.check dd124 (yy124.take 99) 5 plan124 := by decide +kernel
theorem blockx124w0 : Blocked dd124 yy124 5 99 := terminal smallY124 (by decide +kernel) (Tall.checkSound smallD124 _ col124)
theorem thin124 : Thin dd124 yy124 5 := finalRows smallY124 blockx124w0
theorem limit124 : Span.Limit 12 5 Fast.src124 := Span.submitDirect iso124 Quick.cover124 thin124
#print axioms limit124
def dd125 : Bucket := Quick.dd125
def yy125 : Bucket := Quick.yy125
theorem iso125 : Span.HOK 12 Fast.src125 dd125 [] := by decide +kernel
theorem smallD125 : Tall.Small dd125 := by
  have a : dd125.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY125 : Tall.Small yy125 := by
  have a : yy125.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan125 : Tall.Proof := (.done [2,2,1,2,1,8,1,1,2,4,4,4,4,4,4,2,2,1,1,1,1,4,4,4,4,1,8,2,2,1,1,2,1,4,1,1,2,1,2,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,2,1,1,1,2,1,1,1,4,4,1,1,1,1,1,8,1,2,1,1,1,4,1])
theorem col125 : Tall.check dd125 (yy125.take 81) 5 plan125 := by decide +kernel
theorem blockx125w0 : Blocked dd125 yy125 5 81 := terminal smallY125 (by decide +kernel) (Tall.checkSound smallD125 _ col125)
theorem thin125 : Thin dd125 yy125 5 := finalRows smallY125 blockx125w0
theorem limit125 : Span.Limit 12 5 Fast.src125 := Span.submitDirect iso125 Quick.cover125 thin125
#print axioms limit125
def dd126 : Bucket := Quick.dd126
def yy126 : Bucket := Quick.yy126
theorem iso126 : Span.HOK 12 Fast.src126 dd126 [] := by decide +kernel
theorem smallD126 : Tall.Small dd126 := by
  have a : dd126.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY126 : Tall.Small yy126 := by
  have a : yy126.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan126 : Tall.Proof := (.done [1,1,1,2,2,2,2,1,4,4,1,2,2,2,8,4,8,8,4,4,2,1,2,2,1,4,4,4,4,1,1,4,4,2,2,8,8,2,2,2,2,2,8,2,4,4,4,4,2,2,2,1,1,1,4,1,1,1,8,2,2,8,1,8,8,2,2,2,2,2,4,1,1,2,8,2,2,2,2,2,8,2,2])
theorem col126 : Tall.check dd126 (yy126.take 83) 5 plan126 := by decide +kernel
theorem blockx126w0 : Blocked dd126 yy126 5 83 := terminal smallY126 (by decide +kernel) (Tall.checkSound smallD126 _ col126)
theorem thin126 : Thin dd126 yy126 5 := finalRows smallY126 blockx126w0
theorem limit126 : Span.Limit 12 5 Fast.src126 := Span.submitDirect iso126 Quick.cover126 thin126
#print axioms limit126
def dd127 : Bucket := Quick.dd127
def yy127 : Bucket := Quick.yy127
theorem iso127 : Span.HOK 12 Fast.src127 dd127 [] := by decide +kernel
theorem smallD127 : Tall.Small dd127 := by
  have a : dd127.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY127 : Tall.Small yy127 := by
  have a : yy127.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan127 : Tall.Proof := (.done [1,1,1,1,1,8,1,1,2,1,2,2,2,1,2,2,2,1,1,1,1,4,1,1,8,8,4,1,2,1,1,1,1,4,1,2,1,1,1,1,4,1,1,8,1,8,4,4,4,4,1,8,4,4,1,1,4,8,4,8,4,2,2,2,2,1,2,2,2,2,2,1,4,4,1,2,2,2,2,1,1,2,2,2,2,2,2,1,8,8,2,4,2,1,8,2,4])
theorem col127 : Tall.check dd127 (yy127.take 97) 5 plan127 := by decide +kernel
theorem blockx127w0 : Blocked dd127 yy127 5 97 := terminal smallY127 (by decide +kernel) (Tall.checkSound smallD127 _ col127)
theorem thin127 : Thin dd127 yy127 5 := finalRows smallY127 blockx127w0
theorem limit127 : Span.Limit 12 5 Fast.src127 := Span.submitDirect iso127 Quick.cover127 thin127
#print axioms limit127
def dd128 : Bucket := Quick.dd128
def yy128 : Bucket := Quick.yy128
theorem iso128 : Span.HOK 12 Fast.src128 dd128 [] := by decide +kernel
theorem smallD128 : Tall.Small dd128 := by
  have a : dd128.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY128 : Tall.Small yy128 := by
  have a : yy128.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan128 : Tall.Proof := (.done [4,8,8,8,1,1,1,1,1,1,4,8,1,1,4,1,2,2,2,2,2,4,8,2,2,1,1,1,1,1,1,1,1,1,2,2,1,4,1,1,4,4,1,8,2,2,2,8,1,1,1,1,4,4,8,1,2,8,1,1,8,1,4,4,8,2,1,4,1,8,4,2,2,2,1,1,8,1,4,8,2,1,4,2,4,2,2,2,2,1,2,1,2,1,2,2,2,2,16,3,1,1,1,2,2,2,1,3,1,1,1,16,16,1,1,2,1,1,1,1,2,1,2,2,10,2,2,2,8,2,1,3,1,1,1,1,2,2,2,2,2,1,2,1,2,1,8,1,2,2,2,2,1,1,1,2,2,2,2,2,1,2,2,1,1,2,1,2])
theorem col128 : Tall.check dd128 (yy128.take 168) 5 plan128 := by decide +kernel
theorem blockx128w0 : Blocked dd128 yy128 5 168 := terminal smallY128 (by decide +kernel) (Tall.checkSound smallD128 _ col128)
theorem thin128 : Thin dd128 yy128 5 := finalRows smallY128 blockx128w0
theorem limit128 : Span.Limit 12 5 Fast.src128 := Span.submitDirect iso128 Quick.cover128 thin128
#print axioms limit128
end Ribbon
