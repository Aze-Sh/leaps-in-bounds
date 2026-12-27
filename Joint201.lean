import Simples
import FamilyLists
import ScreenGroup25
import ScreenGroup26
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd201 : Bucket := Quick.dd201
def yy201 : Bucket := [75694959,76661295,101827119,110150191,76775983,42091255,9847479,100844247,109200087,109232727,75907815,101073639,109200103,68108519,76234983,101400807,76431591,101597415,109723879,210109287,101605479,168714343,202268775,68927655,101433511,102351015,9855783,68404007,76759847,210133287,76792359,36277447,101605575,101433543,3787911,7965831,7982087,201495387,102257819,67834347,201994603,102322347,67777995,71968203,71972043,76110027,80287947,201995595,80304203,168448243,1463219,135664563,135680435,168710323,109727955,204116179,111712339,212226195,201724899,68096483,202183139,202248675,68112611,101404899,202199267,101601507,168710371,202264803,202256739,2052515,68112803,68899235,202199459,202264995,201995715,202185155,202256835,101405891,170497219,202201283,202257795,2053507,68113795,68900227,202201475,18494061,18436717,85545581,68768365,84497005,85021293,85480045,18551405,85660269,68883053,85529197,85594733,85541485,92881517,93405805,85484653,85602413,85545069,85545517,85660205,85545549,92885581,93409869,76780109,85660237,97079373,17978101,59785973,18240181,76698325,85086933,93344469,18224101,84284389,85070821,101783013,18289125,1987301,68047589,18240229,84300517,18502373,85611237,68834021,84562661,85086949,85480165,85594853,76432101,101597925,85607141,109724389,35214565,102323429,68768997,101274853,101799141,102257893,102307045,51987685,85542117,102319333,2052325,68112613,18305253,18567397,85676261,68899045,51073253,101404901,51990757,85545189,102322405,101601509,85610725,18232165,152449893,135672677,151401317,152187749,152318821,18289509,152376165,152441701,152445797,152449381,152449637,2052709,68112997,18305637,18567781,85676645,68899429,85545573,85611109,102323301,18240421,84300709,85087141,101799333,18305445,84365733,85152165,85611173,101630629,102323365,52020389,85676197,85692581,85704869,152449829,18305829,84366117,85152549,137729317,85676581,18232261,54929861,1989317,2005701,2017989,76436165,85611205,101630661,102323397,52020421,2054341,68114629,68901061,2070725,68131013,68917445,101423301,102340805,101619909,2083013,68143301,18335941,84396229,18598085,85706949,68929733,84658373,85182661,85575877,85641413,85674181,85690565,85676229,85692613,85704901,152449861,2054725,2071109,2083397,85676613,85706821,85706885,18371321,18486009,54659001,5904057,22677177,22680249,85480153,22680281,85594841,88740569,67770345,84543465,84546537,84611561,68818665,85591785,85480169,85594857,85545193,85659881,151663465,84611945,201995625,85545577,85660265,88737705,97076009,21637065,88737737,88745417,5912265,22685385,22688457,97079881,152179697,18502385,18240433,152441777,152457649,85611217,68818913,85592033,202249185,152441825,85595105,68883937,101389793,102307297,85657057,85660129,85611233,68900065,101405921,102323425,85673185,85676257,68884321,85657441,152449889,85660513,85676641,85611425,2053537,68113825,68900257,101406113,102323617,101602721,85673377,85676449,2070305,85676833,22685633,152449985,168704449,85706945,51667518,17245038,96559406,97083438,85575846,85704870,18309926,151139194,51990714,151401274,152449594,84284394,68096490,84349418,84611562,67983594,92883178,17249130,151335786,151401322,84349802,68104554,84357482,84619626,202191210,202256746,202201194,97083690,88745418,68104650,84357578,84619722,51073266,18240434,152441778,18305458,152392114,152457650,152449842,18305842,152449938,202185186,202201314,202201506,85676450,85681538,2595388,17249132,2044524,18297452,18559596,85545580,1989348,85611236,102323428,2054372,68114660,68901092,18297700,152384356,152449892,2054756,85706916,85706948,22688472,84087661,84611693,85135981,85656173,85659757,84349413,85135845,84365541,84627685,85151973,85659877,85672165,84349797,85136229,84365925,84628069,85152357,85660261,85672549,85676133,84345710,84353390,84349804,84357484,85660268,85667948,85674212,85676260,85676644]
theorem iso201 : Span.HOK 12 Fast.src201 dd201 [] := by decide +kernel
theorem smallD201 : Tall.Small dd201 := by
  have a : dd201.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY201 : Tall.Small yy201 := by
  have a : yy201.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan201 : Tall.Proof := (.done [1,2,2,16,2,16,16,4,4,4,1,1,1,2,4,4,2,4,4,8,8,8,8,4,4,4,8,2,2,8,2,4,4,4,4,4,4,16,4,1,1,4,1,1,1,4,4,1,4,8,8,16,8,16,4,4,4,4,1,2,2,4,2,2,2,2,8,2,16,4,2,2,2,4,4,4,4,4,4,4,4,4,4,4,8,1,1,3,2,1,2,2,1,3,2,1,1,2,2,2,2,1,2,1,1,1,1,2,2,1,2,8,2,8,8,1,2,1,1,1,1,1,8,1,8,1,8,3,1,1,1,2,1,2,8,1,8,4,6,8,4,2,4,4,2,2,2,8,8,8,2,3,8,2,4,2,2,2,8,1,1,3,1,2,1,2,1,16,1,1,1,16,8,2,8,2,3,2,2,1,2,2,1,1,2,2,1,1,1,8,2,2,1,1,1,2,2,2,2,16,1,1,1,4,4,8,8,1,8,4,2,4,4,4,4,8,4,4,4,4,8,4,8,4,8,12,4,4,4,4,4,4,4,1,1,4,1,8,16,8,1,8,4,16,1,1,1,1,1,2,1,1,1,1,1,1,1,8,1,2,1,2,1,1,1,1,2,1,1,2,1,1,1,1,1,1,2,1,8,8,16,8,2,1,1,1,1,1,1,1,1,1,1,1,8,4,4,1,1,1,1,1,1,1,1,8,8,8,4,2,8,1,1,16,1,1,1,8,4,2,1,2,2,2,1,2,1,4,1,16,1,1,1,1,4,8,1,16,1,1,16,1,1,16,16,8,2,1,1,1,1,1,16,16,8,16,16,16,16,1,8,4,8,2,1,16,1,1,1,1,2,8,1,2,8,4,4,1,2,1,8,1,4,1])
theorem col201 : Tall.check dd201 (yy201.take 384) 5 plan201 := by decide +kernel
theorem blockx201w1 : Blocked dd201 yy201 5 384 := terminal smallY201 (by decide +kernel) (Tall.checkSound smallD201 _ col201)
def pool201 : ℕ := 0x51b526428da872146d2390a3660d851b126c28398b6141c4db0a0e42dc507036e28da832946d0994a3624ca5135265285a932941d4994a2626ca507136528da072946c4394a26a1ca50b50e5283a872944c4794a0e23ca51b106d28d8136944c49b4a1624da503136d0ad196c146f2310a37914801f5a6448b19b22454cd9022e66c841b58e4207ac72007d6390c32a9c851a52e400f2d72146549b023664d8117326c00f9936041ccdb004f347851b658228da8d13035668981ab1c4c0d19e248b19c9045d4cc922c666491651b248aa8d9045d46c922c276411653b2185a879142cc728a0e639440f31ca2a512e5172584a981ab0d4c0e316a60698b5142cc5a8a0e62d440f316a28389b52418cda920a66d4107336a2c4a475103563a8a1623d450711ea20788f514184fa922c6474906333a18ca85d2408cde822ec64c51bc0a628ce453172580b8b82c25c107236e18a311f146f230541c738291633c10ad13e0946d4c8403f2e4251b51a128da2d098395684c32ab4260b55a120daad0903d568403eab4251a53a128da930946c4d8522c66c251b076120d8bb0946d4384a3689c261954e1305aa70906d5384a34a5c251b11e128d82f098645784c162bc241b15e128d09f0a4584f8581c27c251a07e120d0bf094694b4522ca36291613b108b29d884694bc522427e25c952490ad196485689b240b46d9254a25c92a503e485289f24b92865254a07a928d8934946549a58146ad250b136948519b4946c43a4a32a1d251a12e928c297494681ba48342dd250b11e928509f494281fa48142fd254a12d928d096c85684b64a30a5b215a12b90ad035c81685ae46840f7211a12f908c297c946f2214a37908a51b524500fe522807e691403eb48a916334528de062946e4314a36a18a51b88c528da462946b2314a33918a513c8c5285e462906f2314a37918a11bc8c5283e462845f231481f918a01fc8c53074c6298666314c17318a41b98c5207cc62807e6314836b18a40f58c500fac628c671314c32a98a60ec2c528d296292394b1403d958a01e9ac500f2d628d18a71422c678a51b522541aca92944d4c94a0ea64a117532548b1992946f0294a37214a51b50a518ce25298655294c1d854a51a52a5289a8d2941d469422ea34a61155a528929d294194e9422ca74a619546528d293294654994836a4ca51b526508da932845d499481ea4ca01f526548b1932a458c59522c46ca916136548a89b2845c4d9522866ca912336548319b2a058cd9522c66ca116336528d287298394394c32a1ca51950e518ca872982d4394616a1ca41b50e528da872846d439422ea1ca40f50e500fa87298651394a3289ca31944e530c8a7298615394c22a9ca60954e520caa7298655394432a9ca68a42e528d217298390b9491c85ca51a12e528c297294494b94a14a5ca41a52e528d297284694b94a0ca5ca11652e5207297280794b9422e23ca61115e528909f294184f9422c27ca59052d5289296a92494b5422ca56a39042f5089297a97254134a36249a493924d2c8a92696254934a32a49a51b122d28ca916946541b4a3460da518646d2c8a136962509b4a3284da51a126d28c8936906c49b4a3624da11b126d28c2936944549b4a12a4da419526d28ca936846549b423464dac0d598320daac1903d560c03eab06c0e3583606ac61a8a6530cc16a986c0e31c36068ce1b028d70d81ca346c0d51a320da8d1903d468c03ea346c0e31636072871a839438cc1ca1c6c0d50e3305a871903d438d81c23c6c0d11e320788f1b0184f8d94ca1266a8985361548699a29434d41ca16681651b340b09d980594ecd414a1e64c9584b6051aa59324632c912b19644a34cb22512e59028d72cc32a156c0a316b20588f59861526d80526b6079cc0703cc64380e7321cc17818e60e60c7114c663924f089d90cc24e4934327209e19382598c9cc33814e60bc0a720de053b039819d41cc0ce60e606764301b39a29039cc1c81ce48e40e7305a073922d039c81e81ce68242e7303217392190b9cd0584ae68242d7301616b82590adc50485ee493822f3486117984708bc923845e483036f
def bias201 : ℕ := 0xfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped201 : pool201 = values yy201 := by decide +kernel
theorem total201 : bias201 = high yy201 := by decide +kernel
theorem count201 : 413=yy201.length := by decide +kernel
def chartx201w0 : Bins := [labels 24 0x16701630151013c01390136013100c7005400510050004b004a00490045004200350034003300320031002f002a0025,labels 26 0x14700db00da00d100cd00cc00cb0089004e00390038003700360030002e002d00260024002300220020001f0009000800070003,labels 18 0x17f013d013b011301120111010e00fa00f900f600f300d200d000ce00740072002c002b,labels 2 0x4f004c]
theorem inspectx201w0 : compactInspect dd201 pool201 bias201 413 84082788 413 1 384 5 chartx201w0 := by decide +kernel
theorem blockx201w0 : Blocked dd201 yy201 5 413 := singleStep smallD201 smallY201 shaped201 total201 count201 inspectx201w0 blockx201w1
theorem thin201 : Thin dd201 yy201 5 := finalRows smallY201 blockx201w0
def omit201 : Bucket := []
def perm201 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,384,85,86,87,88,89,90,91,92,93,94,385,386,95,96,97,98,99,387,100,101,102,388,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,389,390,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,391,150,151,152,153,392,154,393,155,156,157,158,159,394,395,160,161,162,163,164,165,166,396,397,167,168,169,170,171,172,173,174,398,175,176,177,399,400,178,179,401,402,180,403,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,404,405,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,406,407,367,368,369,370,408,409,371,372,373,374,375,376,410,411,377,378,379,380,412,381,382,383]
theorem choice201 : Span.exactList Quick.yy201 omit201 yy201 perm201 := by decide +kernel
theorem limit201 : Span.Limit 12 5 Fast.src201 := by
  apply Span.submit iso201 Quick.cover201 smallY201 choice201 thin201
  simp [omit201]
#print axioms limit201
def dd202 : Bucket := Quick.dd202
def yy202 : Bucket := Quick.yy202
theorem iso202 : Span.HOK 12 Fast.src202 dd202 [] := by decide +kernel
theorem smallD202 : Tall.Small dd202 := by
  have a : dd202.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY202 : Tall.Small yy202 := by
  have a : yy202.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan202 : Tall.Proof := (.done [1,1,2,2,2,4,1,4,4,1,1,1,1,2,2,2,1,1,2,2,2,2,2,1,2,4,4,4,1,2,8,2,8,2,2,2,1,1,1,2,2,2,3,2,1,2,2,1,1,1,2,1,8,2,1,1,1,8,1,2,4,6,2,2,2,4,2,2,2,2,2,2,2,2,2,1,1,2,2,1,2,2,2,2,2,2,2,2,8,4,2,2,8,4,4,4,8,2,4,1,8,1,1,2,2,1,1,1,2,2,1,1,1,2,1,1,2,2,1,2,4,8,8,4,1,1])
theorem col202 : Tall.check dd202 (yy202.take 126) 5 plan202 := by decide +kernel
theorem blockx202w0 : Blocked dd202 yy202 5 126 := terminal smallY202 (by decide +kernel) (Tall.checkSound smallD202 _ col202)
theorem thin202 : Thin dd202 yy202 5 := finalRows smallY202 blockx202w0
theorem limit202 : Span.Limit 12 5 Fast.src202 := Span.submitDirect iso202 Quick.cover202 thin202
#print axioms limit202
def dd203 : Bucket := Quick.dd203
def yy203 : Bucket := Quick.yy203
theorem iso203 : Span.HOK 12 Fast.src203 dd203 [] := by decide +kernel
theorem smallD203 : Tall.Small dd203 := by
  have a : dd203.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY203 : Tall.Small yy203 := by
  have a : yy203.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan203 : Tall.Proof := (.done [16,8,4,2,2,8,2,2,8,2,2,2,8,2,2,2,2,8,2,4,8,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,2,1,1,2,1,1,4,4,2,2,4,4,4,1,2,4,4,4,1,1,1,1,1,1,4,4,2,16,1,1,1,2,1,2,2,1,16,2,8,1,4,4,4,4,2,2,1,2,2,2,2,2,3,16,2,1,16,2,2,1,16,1,1,2,1,1,3,1,2,8,2,1,2,1,2,2,2,1,2,2,2,2,1,16,16,16,2,16,1,16,16,2,2,1,1,16,16,16,16,2,16,16,1,1,1,4,4,4,2,2,8,8,1,8,1,2,2,1,2,2,2,2,2,1,2,1,1,2,2,2,8,8,16,16,2,1,2,2,2,2,2,1,1,1,2,1,2,2,4,4,16,4,1,8,8,8,2,8,2,8,1,2,2,2,4,8,1,1,1,4,2,8,2,2,1,8,8,8,4,4,4,8,4,16,1,2,2,2,16,2,2,1,2,2,2,2,2,2,16,2,2,1])
theorem col203 : Tall.check dd203 (yy203.take 238) 5 plan203 := by decide +kernel
theorem blockx203w0 : Blocked dd203 yy203 5 238 := terminal smallY203 (by decide +kernel) (Tall.checkSound smallD203 _ col203)
theorem thin203 : Thin dd203 yy203 5 := finalRows smallY203 blockx203w0
theorem limit203 : Span.Limit 12 5 Fast.src203 := Span.submitDirect iso203 Quick.cover203 thin203
#print axioms limit203
def dd204 : Bucket := Quick.dd204
def yy204 : Bucket := Quick.yy204
theorem iso204 : Span.HOK 12 Fast.src204 dd204 [] := by decide +kernel
theorem smallD204 : Tall.Small dd204 := by
  have a : dd204.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY204 : Tall.Small yy204 := by
  have a : yy204.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan204 : Tall.Proof := (.done [1,8,4,1,4,4,4,4,4,4,4,8,4,4,1,8,1,1,1,8,1,8,8,1,1,4,8,8,1,1,8,8,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,8,2,2,4,2,2,4,2,4,4,4,4,4,2,2,8,4,4,2,4,1,1,1,1,1,4,1,1,2,1,1,4,2,8,8,1,1,8,1,1,8,4,2,2,1,1,1,2,2,1,4,2,8,1,8,8,1,1,1,8,2,2,8,2,16,2,2,4,2,2,2,1,2,8,2,1,3,1,2,1,1,1,2,1,8,1,8,1,4,1,1,4,2,16,2,2,2,2,1,4,4,4,2,2,4,4,1,8,1,1,8,1,4,2,2,2,4,4,2,4,4,8,2,4,4,2,1])
theorem col204 : Tall.check dd204 (yy204.take 180) 5 plan204 := by decide +kernel
theorem blockx204w0 : Blocked dd204 yy204 5 180 := terminal smallY204 (by decide +kernel) (Tall.checkSound smallD204 _ col204)
theorem thin204 : Thin dd204 yy204 5 := finalRows smallY204 blockx204w0
theorem limit204 : Span.Limit 12 5 Fast.src204 := Span.submitDirect iso204 Quick.cover204 thin204
#print axioms limit204
def dd205 : Bucket := Quick.dd205
def yy205 : Bucket := [42047599,176261231,176263279,103909423,171018287,204572719,111249455,112232495,170494031,79218703,155265591,46217271,172503703,110114983,114309159,46250055,204089991,14186631,77101191,80771207,114309255,79210631,104376455,112240775,114323591,137463355,168920635,169969211,170952251,169018939,170985019,171050555,171016763,173212219,171017755,137464619,204540715,204572971,169051691,171083307,111250475,112233515,137004747,170034891,170428107,12110923,173246539,171017779,173220403,77770115,94514563,94545283,168120445,176492669,176509021,42309741,109385837,109414509,176523373,210077805,176525421,204572973,112494637,78432333,84224821,151333685,201665333,155519797,90442549,155527733,155537973,109393973,89417781,91506741,9271381,91514901,78948741,112502917,172167801,176525433,171017785,173213241,112495665,44111422,42283582,142946878,176435774,176493118,176501278,42309742,176523374,176525422,44111534,134948526,75703982,142812846,201533102,143206062,201991854,209856174,210249390,209913518,170460846,111216302,204080814,176239278,68051630,109388462,176497326,210117294,111219886,209921198,9023022,11111982,209921582,170493486,9284142,210053678,176501294,77114414,111250478,79203374,104369198,112233518,34977838,42317870,43300910,102053934,109393966,110377006,45389870,112465966,102082606,109422638,110405678,112494638,60871758,42317902,61132878,11118222,209921678,204088974,170493582,112500878,11120142,79211534,78936078,45398030,112474126,112502798,112488462,44111542,142943926,176490166,143209142,170463926,9255478,12925494,13384246,30153270,155527734,30157366,170472086,51172454,9252518,75837094,76295846,78384806,209921702,210052774,210118310,210053798,9285158,112495654,53793830,91510822,61133894,9285254,11120262,11316870,78392966,78425222,37337222,112502918,170492730,173220410,209921706,56693706,51225290,37331850,51192754,51225394,51225490,61121426,112503170,176501308,209921708,100889036,210052788,112503172,151737072,172044855,173090871,168112702,176239166,176497214,176500798,168374966,176239286,176497334,176501302,176501310,176501306,209921710,209790638,209920686,210051758,36800059,171017787,171017275,171017771,103910443,37325870,103910446,171017786]
theorem iso205 : Span.HOK 12 Fast.src205 dd205 [] := by decide +kernel
theorem smallD205 : Tall.Small dd205 := by
  have a : dd205.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY205 : Tall.Small yy205 := by
  have a : yy205.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan205 : Tall.Proof := (.done [4,4,4,1,4,1,4,1,4,16,2,1,2,1,1,1,8,1,8,1,1,16,16,8,1,4,4,4,4,2,4,2,4,2,4,4,4,4,4,4,4,1,4,4,4,4,4,4,2,8,1,8,2,2,2,4,1,1,4,1,4,4,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,4,4,4,4,1,2,2,2,2,2,2,16,2,16,2,16,8,8,16,8,16,8,8,16,2,2,8,2,8,2,2,8,4,8,8,16,16,2,8,1,2,1,8,1,16,8,16,8,8,1,1,1,16,1,1,1,1,16,16,8,16,8,8,8,2,1,8,8,1,8,1,1,1,2,2,2,2,2,2,2,2,2,2,1,2,16,1,1,1,16,8,8,16,1,1,16,16,1,16,8,8,16,1,1,8,1,4,2,8,2,2,8,2,2,2,8,8,2,8,8,8,1,2])
theorem col205 : Tall.check dd205 (yy205.take 201) 5 plan205 := by decide +kernel
theorem blockx205w4 : Blocked dd205 yy205 5 201 := terminal smallY205 (by decide +kernel) (Tall.checkSound smallD205 _ col205)
def pool205 : ℕ := 0xa31863a318c61708e630b8c631856a31862b518c21da8c618ec4630c76c8522ae641915732049ab99064d5ca85323a542991f2a14c8d950a456ca8132b6504995b2a14c0f950a447ca81323e502991f2944a0dd482646e90b52f035a54c232149ad0c06e398c8326ac542991e1ad2a608749472430da392186d1990c348ec8473471430da2ca1b089e5320c9aa94a64474a29833a35a544308e6e218959590c4ac2e86056574302a6ba1811b5d0c3a4d4462ba2c130cd35098d69184c08dae26642955332189a9990a4d4cc8326a625607531230ba9890a5d4c08d2ea61866a3328a4ca58398546c9452a360e60d1b0330e8d818a746c08d3a36514895b2224cad950a0d6c88526b61508b5b1ad1c038d69501c6b4380e15a5c0712d1e038971581c0a9ae0e35a504728a61a398544d1cc83268e054d3470e93413850b709c3a0d44e35a44171a52a0b8d0b505c615a82e35a0c170ad260b8d28705c685382e30a9c170a52e0b850b705c215b82e358461718e230b8971185c6a18c2e24c56172a14c8b990a545c08daa2e514c317320c98b81531c5c089ae2e64192571a8452b990c455ca8522ae342915710398ab9502655cc2a06ae350835728a41ab99060d5cc8826ae641135730289ab91124d5cc0326ae4419357120c9ab90164d5c2a116ae542c8372a1621b850b30dca85321e542891f2a10c8f910a647c285323e1508b1f1ad230c54a60c72a318639542c83ca90c49e4d69510a4b4a9852ba340a8235e154ae8906a55468353429c1aa51548d528a546a5640b354a2859ab014acd520a566a5052b3525664269ad220b5863125aa85906d642c436aa1621b4d0b10da685186d142cc36aa15417550a20faa05507d2d152c19688b60c9455b06a532233518c319a94e212c1719896a2886cb5114365a0aa1b2cd6118566a18c2b5194315a84e18ad8631256c310b2b418c595a8c6186d4a60476a31823b519031da8c418ed4260c76a30863b510c31da84618ed0630c766d07087358544398e2a21c971510e6d038872683c439261e21c1b0f10ec2a2a87160dc239b40e09cd20714ea4832971609c1ba504a8dc971901ea29884f35844179a8620bd863105ea31882f318c417aa0641bd50310de281986f
def bias205 : ℕ := 0xfffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffcfffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped205 : pool205 = values yy205 := by decide +kernel
theorem total205 : bias205 = high yy205 := by decide +kernel
theorem count205 : 225=yy205.length := by decide +kernel
def chartx205w3 : Bins := [labels 19 0xaf00a700790052004c004b004a003f003e003d003b0039003800370032002d002900090005,labels 15 0xc800bb0071006800650033002c002b002a0027002500240023001f001c,labels 2 0x310028]
theorem inspectx205w3 : compactInspect dd205 pool205 bias205 225 167845942 211 2 201 5 chartx205w3 := by decide +kernel
theorem blockx205w3 : Blocked dd205 yy205 5 211 := singleStep smallD205 smallY205 shaped205 total205 count205 inspectx205w3 blockx205w4
def chartx205w2 : Bins := [labels 15 0x790068003f003d003300320031002d002a002500240023001500090005,labels 8 0x4c004b004900480044004000130011,labels 1 0x12]
theorem inspectx205w2 : compactInspect dd205 pool205 bias205 225 176501306 213 2 211 5 chartx205w2 := by decide +kernel
theorem blockx205w2 : Blocked dd205 yy205 5 213 := singleStep smallD205 smallY205 shaped205 total205 count205 inspectx205w2 blockx205w3
def chartx205w1 : Bins := [labels 8 0xae0052004b00490048003f002d0029,labels 14 0xbf00b000a30050002f002700260022001f001e001d001c001b001a,labels 8 0xb80051004e002e0023002100200019]
theorem inspectx205w1 : compactInspect dd205 pool205 bias205 225 209789614 217 2 213 5 chartx205w1 := by decide +kernel
theorem blockx205w1 : Blocked dd205 yy205 5 217 := singleStep smallD205 smallY205 shaped205 total205 count205 inspectx205w1 blockx205w2
def chartx205w0 : Bins := [labels 32 0xc600c500c400c100c000be00ab00aa00d100d0009a0092006d00d800d7006a004c004400420041004000330032003100180014000f000e000d000c000b00c9,labels 23 0xc800c300bf00d200a0009f009e009d009c00cf0055004e004a004900480046004500430038003600350034000a,labels 15 0xb500b400b300af00a700a600a10075004b0047003f0013001200110010]
theorem inspectx205w0 : compactInspect dd205 pool205 bias205 225 36799530 225 2 217 5 chartx205w0 := by decide +kernel
theorem blockx205w0 : Blocked dd205 yy205 5 225 := singleStep smallD205 smallY205 shaped205 total205 count205 inspectx205w0 blockx205w1
theorem thin205 : Thin dd205 yy205 5 := finalRows smallY205 blockx205w0
def omit205 : Bucket := []
def perm205 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,201,11,202,12,13,14,15,16,17,18,19,20,21,22,23,24,217,218,25,26,27,28,29,30,31,32,33,219,34,35,36,37,38,220,39,221,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,211,85,203,204,86,87,205,206,88,89,90,91,92,93,94,213,95,96,97,214,98,99,100,101,102,103,104,105,106,215,107,108,216,109,110,111,112,113,114,115,116,117,118,119,222,223,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,207,208,155,209,156,157,158,159,160,161,210,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,224,212,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200]
theorem choice205 : Span.exactList Quick.yy205 omit205 yy205 perm205 := by decide +kernel
theorem limit205 : Span.Limit 12 5 Fast.src205 := by
  apply Span.submit iso205 Quick.cover205 smallY205 choice205 thin205
  simp [omit205]
#print axioms limit205
def dd206 : Bucket := Quick.dd206
def yy206 : Bucket := Quick.yy206
theorem iso206 : Span.HOK 12 Fast.src206 dd206 [] := by decide +kernel
theorem smallD206 : Tall.Small dd206 := by
  have a : dd206.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY206 : Tall.Small yy206 := by
  have a : yy206.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan206 : Tall.Proof := (.done [4,4,4,1,1,1,1,1,1,16,1,4,4,4,4,1,4,2,2,8,1,1,1,2,1,1,16,1,8,4,4,4,8,8,4,16,8,4,8,2,16,16,2,2,1,1,1,2,1,16,2,2,3,1,1,16,16,16,16,16,16,2,2,1,1,1,16,1,1,1,8,2,2,8,1,1,8,1,2,2,8,2,2,8,1,8,1,1,1,1,1,1,2,1,1,1,16,1,1,1,16,2,2,2,2,2,2,10,2,2,2,2,2,2,2,2,2,1,16,16,16,8,16,4,2,2,2,2,2,16,2,8,8,1,2,4,2,2,8,2,2,2,2,16,2,2,2,16,16,2,2,2,8,2])
theorem col206 : Tall.check dd206 (yy206.take 154) 5 plan206 := by decide +kernel
theorem blockx206w0 : Blocked dd206 yy206 5 154 := terminal smallY206 (by decide +kernel) (Tall.checkSound smallD206 _ col206)
theorem thin206 : Thin dd206 yy206 5 := finalRows smallY206 blockx206w0
theorem limit206 : Span.Limit 12 5 Fast.src206 := Span.submitDirect iso206 Quick.cover206 thin206
#print axioms limit206
def dd207 : Bucket := Quick.dd207
def yy207 : Bucket := Quick.yy207
theorem iso207 : Span.HOK 12 Fast.src207 dd207 [] := by decide +kernel
theorem smallD207 : Tall.Small dd207 := by
  have a : dd207.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY207 : Tall.Small yy207 := by
  have a : yy207.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan207 : Tall.Proof := (.done [4,4,4,2,2,2,2,10,2,2,2,2,2,2,2,2,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,8,4,4,4,4,4,4,2,2,2,4,4,4,4,4,4,16,8,8,16,8,8,8,8,16,2,2,4,12,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,2,4,4,2,4,4,8,4,8,2,4,4,2,16,2,2,2,16,16,16,1,16,1,1,16,2,2,8,16,16,16,2,18,2,2,16,2,2,2,2,2,2,2,2,2,16,16,4,2,2,2,8,4,4,8,8,2,2,8,1,2,2,4,2,4,16,8,16,2,4,4,4,4,4,4,16,2,4,4,4,4,1,2,8,8,1,1,8,1,2,1,1,2,2,2,2,1,1,1,2,2,1,8,16,4,16,16,16,1,16,1,8,8,8,8,8,8,2,2,8,8,1,1,8,1,1,1,8,2,2,4,2,2])
theorem col207 : Tall.check dd207 (yy207.take 216) 5 plan207 := by decide +kernel
theorem blockx207w0 : Blocked dd207 yy207 5 216 := terminal smallY207 (by decide +kernel) (Tall.checkSound smallD207 _ col207)
theorem thin207 : Thin dd207 yy207 5 := finalRows smallY207 blockx207w0
theorem limit207 : Span.Limit 12 5 Fast.src207 := Span.submitDirect iso207 Quick.cover207 thin207
#print axioms limit207
def dd208 : Bucket := Quick.dd208
def yy208 : Bucket := Quick.yy208
theorem iso208 : Span.HOK 12 Fast.src208 dd208 [] := by decide +kernel
theorem smallD208 : Tall.Small dd208 := by
  have a : dd208.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY208 : Tall.Small yy208 := by
  have a : yy208.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan208 : Tall.Proof := (.done [1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,1,4,4,1,1,1,3,1,2,1,1,2,1,1,1,1,1,1,8,1,1,4,1,1,8,1,8,4,4,1,1,1,1,1,8,8,4,1,1,1,3,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,4,2,2,2,1,2,1,1,2,1,8,1,4,2,8,2,1,2,2,2,2,2,2,2,2,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,1,4,2,2])
theorem col208 : Tall.check dd208 (yy208.take 131) 5 plan208 := by decide +kernel
theorem blockx208w0 : Blocked dd208 yy208 5 131 := terminal smallY208 (by decide +kernel) (Tall.checkSound smallD208 _ col208)
theorem thin208 : Thin dd208 yy208 5 := finalRows smallY208 blockx208w0
theorem limit208 : Span.Limit 12 5 Fast.src208 := Span.submitDirect iso208 Quick.cover208 thin208
#print axioms limit208
def dd209 : Bucket := Quick.dd209
def yy209 : Bucket := Quick.yy209
theorem iso209 : Span.HOK 12 Fast.src209 dd209 [] := by decide +kernel
theorem smallD209 : Tall.Small dd209 := by
  have a : dd209.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY209 : Tall.Small yy209 := by
  have a : yy209.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan209 : Tall.Proof := (.done [8,2,8,1,2,2,8,8,2,1,1,4,4,4,4,2,2,2,2,2,2,4,2,8,2,2,2,2,2,1,1,2,2,2,2,2,2,4,1,1,2,4,8,8,4,2,2,2,2,4,4,4,2,4,2,2,4,4,4,1,4,2,2,2,4,4,4,4,4,4,1,2,2,2,4,1,4,4,4,1,2,1,1,2,1,1,1,1,1,2,2,1,8,1,8,4,4,8,1,2,8,4,4,4,4,1,1,8,2,4,1,1,8,2,1,1,4,4,4,1,1,1,1,1,1])
theorem col209 : Tall.check dd209 (yy209.take 125) 5 plan209 := by decide +kernel
theorem blockx209w0 : Blocked dd209 yy209 5 125 := terminal smallY209 (by decide +kernel) (Tall.checkSound smallD209 _ col209)
theorem thin209 : Thin dd209 yy209 5 := finalRows smallY209 blockx209w0
theorem limit209 : Span.Limit 12 5 Fast.src209 := Span.submitDirect iso209 Quick.cover209 thin209
#print axioms limit209
def dd210 : Bucket := Quick.dd210
def yy210 : Bucket := Quick.yy210
theorem iso210 : Span.HOK 12 Fast.src210 dd210 [] := by decide +kernel
theorem smallD210 : Tall.Small dd210 := by
  have a : dd210.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY210 : Tall.Small yy210 := by
  have a : yy210.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan210 : Tall.Proof := (.done [1,1,1,1,8,1,1,2,2,2,1,1,1,2,1,1,3,1,2,2,2,1,1,1,2,1,2,2,2,2,2,1,4,2,4,4,2,1,4,4,4,1,3,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,2,2,1,2,2,2,1,1,1,1,1,2,2,1,2,1,4,4,1,1,2,4,4,4,2,2,4,4,4,4,1,2,2,2,2,1,2,2,4,4,1,2,1,8,2])
theorem col210 : Tall.check dd210 (yy210.take 104) 5 plan210 := by decide +kernel
theorem blockx210w0 : Blocked dd210 yy210 5 104 := terminal smallY210 (by decide +kernel) (Tall.checkSound smallD210 _ col210)
theorem thin210 : Thin dd210 yy210 5 := finalRows smallY210 blockx210w0
theorem limit210 : Span.Limit 12 5 Fast.src210 := Span.submitDirect iso210 Quick.cover210 thin210
#print axioms limit210
def dd211 : Bucket := Quick.dd211
def yy211 : Bucket := Quick.yy211
theorem iso211 : Span.HOK 12 Fast.src211 dd211 [] := by decide +kernel
theorem smallD211 : Tall.Small dd211 := by
  have a : dd211.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY211 : Tall.Small yy211 := by
  have a : yy211.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan211 : Tall.Proof := (.done [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,4,1,4,2,1,2,1,1,2,8,8,2,2,4,2,1,1,4,4,2,4,4,1,1,4,4,1,4,4,4,4,2,4,4,4,4,1,2,2,4,4,4,2,4,4,4,1,1,4,1,2,8,1,4,4,4,1,4,1,1,4,4,1,4,4,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,8,1,2,4,4,1,1,1,1,4,4,1,4,1,1,4,1,1,4,1,1,1])
theorem col211 : Tall.check dd211 (yy211.take 150) 5 plan211 := by decide +kernel
theorem blockx211w0 : Blocked dd211 yy211 5 150 := terminal smallY211 (by decide +kernel) (Tall.checkSound smallD211 _ col211)
theorem thin211 : Thin dd211 yy211 5 := finalRows smallY211 blockx211w0
theorem limit211 : Span.Limit 12 5 Fast.src211 := Span.submitDirect iso211 Quick.cover211 thin211
#print axioms limit211
def dd212 : Bucket := Quick.dd212
def yy212 : Bucket := Quick.yy212
theorem iso212 : Span.HOK 12 Fast.src212 dd212 [] := by decide +kernel
theorem smallD212 : Tall.Small dd212 := by
  have a : dd212.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY212 : Tall.Small yy212 := by
  have a : yy212.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan212 : Tall.Proof := (.done [1,1,1,2,2,2,2,1,2,8,2,2,2,2,2,1,2,2,2,1,1,1,1,1,1,1,1,4,4,1,3,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,1,1,4,4,1,1,1,1,1,1,4,1,4,1,1,1,2,1,2,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,4,4,8,8,2,2,8,1,8,4,2,4,1,1,1,1,1,1,1,1,1,8,1,4,8,4,8,4,4,4,4,4,4,4,2,1,2,6,8,4,2,2,8,2,1,2,2,1,2,1,2,2,2,2,2,8,4,8,8,2,1,1,3,1,1,1,1,2,2,2,1,2,2,1,1,2,8,8,2,2,2,2,2,2,8,2,2,1])
theorem col212 : Tall.check dd212 (yy212.take 216) 5 plan212 := by decide +kernel
theorem blockx212w0 : Blocked dd212 yy212 5 216 := terminal smallY212 (by decide +kernel) (Tall.checkSound smallD212 _ col212)
theorem thin212 : Thin dd212 yy212 5 := finalRows smallY212 blockx212w0
theorem limit212 : Span.Limit 12 5 Fast.src212 := Span.submitDirect iso212 Quick.cover212 thin212
#print axioms limit212
end Ribbon
