import Simples
import FamilyLists
import ScreenGroup95
import ScreenGroup96
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd764 : Bucket := Quick.dd764
def yy764 : Bucket := Quick.yy764
theorem iso764 : Span.HOK 12 Fast.src764 dd764 [] := by decide +kernel
theorem smallD764 : Tall.Small dd764 := by
  have a : dd764.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY764 : Tall.Small yy764 := by
  have a : yy764.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan764 : Tall.Proof := (.done [1,1,4,4,4,1,4,8,4,1,4,1,1,1,1,1,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2,1,1,1,1,3,2,1,1,1,1,1,1,1,2,1,4,4,4,4,2,16,16,16,1,1,1,1,1,2,1,1,2,2,16,3,1,8,2,1,2,1,2,1,1,1,2,2,1,1,1,16,1,8,8,1,8,16,2,16,8,2,2,8,1,8,1,1,1,1,1,2,2,18,2,2,2,2,16,2,2,2,2,2,1,16,2,2,2,2,2,1,2,2,2,1,2,2,2,2,2,2,2,2,1,1,1,1,2,4,4,4,2,16,8,16,4,2,4,8,8,8,2,2,4,16,4,2,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,20,4,4,4,4,4,16,4,4,4,4,2,16,8,16,4,4,4,4,16,4,8,2,8,8,4,4,4,4,4,16,16,16,16,8,8,8,16,16,16,16,16,16,8,8,8,8,2,2,2,16,1,1,2,1,8,8,16,8,4,2,16,4,4,16,8,4,2,2,4,4,16,2,1,2,2])
theorem col764 : Tall.check dd764 (yy764.take 250) 5 plan764 := by decide +kernel
theorem blockx764w0 : Blocked dd764 yy764 5 250 := terminal smallY764 (by decide +kernel) (Tall.checkSound smallD764 _ col764)
theorem thin764 : Thin dd764 yy764 5 := finalRows smallY764 blockx764w0
theorem limit764 : Span.Limit 12 5 Fast.src764 := Span.submitDirect iso764 Quick.cover764 thin764
#print axioms limit764
def dd765 : Bucket := Quick.dd765
def yy765 : Bucket := Quick.yy765
theorem iso765 : Span.HOK 12 Fast.src765 dd765 [] := by decide +kernel
theorem smallD765 : Tall.Small dd765 := by
  have a : dd765.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY765 : Tall.Small yy765 := by
  have a : yy765.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan765 : Tall.Proof := (.done [2,4,4,4,2,1,2,2,4,4,1,4,1,2,4,4,4,4,4,4,4,4,4,8,4,4,4,1,1,1,1,2,8,8,8,8,8,2,2,1,1,2,2,2,8,8,2,16,1,1,16,16,16,1,1,1,2,1,1,3,1,1,1,1,1,5,1,1,1,4,1,1,1,16,16,1,1,1,1,1,1,1,16,2,16,16,16,1,1,1,1,1,4,1,1,8,8,8,8,8,4,8,4,8,8,16,8,16,8,16,16,16,4,8,16,4,16,4,16,16,8,16,16,1,8,1,1,8,8,1,1,1,1,9,1,1,1,1,1,8,1,8,8,8,1,1,1,16,16,16,16,16,1,4,4,4,16,16,16,16,4,2,8,4,1,4,16,4,8,4,2,4,4,4,2,4,4,4,2,6,2,2,4,2,4,2,4,4,4,4,2,2,2,4,4,4,2,2,2,4,1,1,2,2,4,2,4,4,2,2,2,2,2,2,4,8,8,8,8,8,8,1,1,8,1,2,8,16,8,8,8,8,8,8,8,8,8,8,8,2,8,1,8,16,1,1,1,4,16,16,16,8,16,8,4,1,16,1])
theorem col765 : Tall.check dd765 (yy765.take 258) 5 plan765 := by decide +kernel
theorem blockx765w0 : Blocked dd765 yy765 5 258 := terminal smallY765 (by decide +kernel) (Tall.checkSound smallD765 _ col765)
theorem thin765 : Thin dd765 yy765 5 := finalRows smallY765 blockx765w0
theorem limit765 : Span.Limit 12 5 Fast.src765 := Span.submitDirect iso765 Quick.cover765 thin765
#print axioms limit765
def dd766 : Bucket := Quick.dd766
def yy766 : Bucket := Quick.yy766
theorem iso766 : Span.HOK 12 Fast.src766 dd766 [] := by decide +kernel
theorem smallD766 : Tall.Small dd766 := by
  have a : dd766.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY766 : Tall.Small yy766 := by
  have a : yy766.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan766 : Tall.Proof := (.done [1,2,1,1,1,1,1,4,1,1,8,8,8,8,1,8,1,16,8,1,8,2,2,2,2,8,8,8,8,8,8,8,8,2,2,1,2,2,2,2,1,1,2,8,8,1,1,16,1,4,1,1,4,1,1,1,1,2,3,1,8,1,16,1,8,1,1,1,1,8,8,1,1,8,2,8,1,8,8,8,1,1,1,1,8,1,1,1,8,1,2,1,2,1,1,1,2,16,1,1,8,8,2,2,1,1,8,4,1,1,16,16,1,2,8,2,4,4,1,4,4,4,1,4,4,8,8,8,8,2,8,4,2,2,2,8,2,2,4,4,4,2,8,1,1,4,8,1,8,2,16,1,16,8,1,2,1,8,2,2,2,4,2,1,8,1,1,1])
theorem col766 : Tall.check dd766 (yy766.take 168) 5 plan766 := by decide +kernel
theorem blockx766w0 : Blocked dd766 yy766 5 168 := terminal smallY766 (by decide +kernel) (Tall.checkSound smallD766 _ col766)
theorem thin766 : Thin dd766 yy766 5 := finalRows smallY766 blockx766w0
theorem limit766 : Span.Limit 12 5 Fast.src766 := Span.submitDirect iso766 Quick.cover766 thin766
#print axioms limit766
def dd767 : Bucket := Quick.dd767
def yy767 : Bucket := [201672767,151423087,69421231,203835439,69471959,137628375,203688663,204475095,203689175,92571223,160727639,203705431,151817303,135564183,137628567,203819623,210141799,69618887,203836615,136727751,201739463,203574471,203705543,203820231,203834567,203835591,3051079,10929735,78038599,69649991,75941447,77776455,77907527,78005831,78022215,137267783,11977287,78037575,78824007,203836487,137268295,78038087,137661319,69649799,203834759,137266567,203851143,204113287,3590535,203835783,203836551,137267975,78038535,103989643,111412963,44262947,203836611,3845699,11978307,78038595,78825027,11978499,88279229,23203037,153226461,155323613,3034205,137251933,135154781,136727645,136989789,137120861,151424093,155356253,155487325,137235549,155978845,137249885,137250909,155356317,90311837,69946397,73616413,205868061,204033053,137251869,203836445,74075165,204098589,206195741,88327197,137251917,90358925,108118157,91406477,210111093,73666261,203820245,90311893,91359445,77991509,96765525,137251925,203836501,204098645,156011605,139758485,206210453,91359637,44309221,111413989,111416037,203836613,78038597,7128965,74106245,90359173,90752389,91406725,151402617,151402809,210119737,2522201,3042393,137243737,137251929,3568729,18273369,89294233,91358617,89310489,91374873,137247001,3046425,10910761,78015529,78017577,11981897,53662793,24298889,91407753,74630537,87213449,89310601,90359177,91276681,91374985,91391369,91406729,91407497,91407625,160708913,91360465,3570769,30714273,14002849,8040001,91407745,156533342,136981102,137235054,24289870,7605206,137628630,139725782,73666262,139758422,156533590,156009814,154155350,154675542,156010838,156535126,156797270,96765526,204024918,156011606,139758486,154679574,203834822,203835846,203836614,137268038,8031046,8038726,24291654,24684870,6991430,78038598,8038982,171197274,156533594,11981386,108118410,108071634,30705490,11978562,8040002,3042396,137243740,137251932,137243244,91359700,69954644,151402872,91407752,156533653,156009877,156535189]
theorem iso767 : Span.HOK 12 Fast.src767 dd767 [] := by decide +kernel
theorem smallD767 : Tall.Small dd767 := by
  have a : dd767.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY767 : Tall.Small yy767 := by
  have a : yy767.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan767 : Tall.Proof := (.done [8,4,1,1,4,4,4,8,4,2,4,8,8,8,4,2,4,1,3,1,1,1,1,2,1,1,8,1,3,1,1,1,1,2,1,8,1,1,1,2,8,1,4,1,2,1,1,16,1,2,2,4,1,16,1,4,1,1,1,1,1,1,2,2,2,2,1,3,8,2,2,1,2,2,2,2,8,1,2,2,2,2,2,2,2,2,2,2,2,2,2,1,16,16,16,4,2,2,2,2,2,2,8,2,2,8,16,2,2,4,4,4,2,1,1,16,16,16,16,8,2,2,1,1,2,1,1,2,16,2,16,2,2,2,1,1,1,1,1,1,3,1,2,16,2,16,2,1,2,1,2,4,2,1,4,4,16,16,8,8,8,16,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,16,8,1,1,1,4,4,16,16,8,1,1,16,8,8,1,16,16,4,1,1,1,8,1,8,16,2,8,1])
theorem col767 : Tall.check dd767 (yy767.take 206) 5 plan767 := by decide +kernel
theorem blockx767w1 : Blocked dd767 yy767 5 206 := terminal smallY767 (by decide +kernel) (Tall.checkSound smallD767 _ col767)
def pool767 : ℕ := 0x95489954a642caa5520e54ae58b109063978215b62a15c8275105c54d882e4c5c417162e00b9b1700f55c840b6c7420ea43a919c42b48ce383140b6d24a4aa41ad28d10d680f5548c4a6c646035572305e2a5182e5528c07aa94603d45a320ba2d1984c998cc2649c661322e324e0e4590a9172c94c8c56614962b171219592b112ac95489564a644ab24e0a55926072ac94c85564aa41ab21522d588c81dac8540bd641a05eb01d02f582e5449c82e0a6e415153725520978ae58b0207aae4106ad5508752a68406cf8a25720cd14ca1c9895cb1424ae58912572c1892b942c495c91624ae18b12562c5892a962c494cb16248e58b12572c5890b962c48ccb512416da8924a6742925336148299f0a405cf83282e39192b9228c954b1464ae40b32552859908b6a2c80d9d16505c98b282e2c59017362c8099f16590c587290639394831c3c95cb0614ad18b0a562c58523562c281b31e1494d8c8ac264cc535209729a902b9454835ca572099562542caa1522e5529918aac2a4c55613262aa0b93154b890caa4a60e552b9046a9588335584c19aa4640ed5643053a95cb0234ce3811a562c48d4172626950f1075894983ac2a4c1d235260eb099307505c983ac294c1d622a60e918d3074856983a5620c9d4a1464ea0b9217505c88ba94c0c5d417062ea512317528518ba9068c5d416262ea0a9317504c98ba80e4c5d417262e80b9317528419ba9220cdd0b1066e950c22f416d8e064b2c643253632182db190c0755c86c264cc3151b3119a901b8cc6583164a6c6074174583b099321d84c930e036c98761542c3b09a161d05d0b0ec26458721362c3a0d22e1c94d888e82e8c47613262392cb091c94d848e0b6c2474174523929a191c94c8c8e4a4c6472516323921b191c84d8c8e4a6c647053632380ba391d84c918ec2644c76130663b091331d844998ec064cc74132663b099331c84c998ec8682676130533a0d02e5d029172e90c8c57612262ba652095cb090caec240cd7618056bb0902b5d06815ae4240ed76132417908d22bd20d10dec05483f
def bias767 : ℕ := 0xfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped767 : pool767 = values yy767 := by decide +kernel
theorem total767 : bias767 = high yy767 := by decide +kernel
theorem count767 : 209=yy767.length := by decide +kernel
def chartx767w0 : Bins := [labels 20 0xc400c000be00bc008a0089008800870086003d003c003b003a00380037003600350026001f0002,labels 13 0xcb00c900c500bd00bb00b800b700af00a100a0009f009c0039]
theorem inspectx767w0 : compactInspect dd767 pool767 bias767 209 155484565 209 2 206 5 chartx767w0 := by decide +kernel
theorem blockx767w0 : Blocked dd767 yy767 5 209 := singleStep smallD767 smallY767 shaped767 total767 count767 inspectx767w0 blockx767w1
theorem thin767 : Thin dd767 yy767 5 := finalRows smallY767 blockx767w0
def omit767 : Bucket := []
def perm767 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,206,107,207,208,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205]
theorem choice767 : Span.exactList Quick.yy767 omit767 yy767 perm767 := by decide +kernel
theorem limit767 : Span.Limit 12 5 Fast.src767 := by
  apply Span.submit iso767 Quick.cover767 smallY767 choice767 thin767
  simp [omit767]
#print axioms limit767
def dd768 : Bucket := Quick.dd768
def yy768 : Bucket := Quick.yy768
theorem iso768 : Span.HOK 12 Fast.src768 dd768 [] := by decide +kernel
theorem smallD768 : Tall.Small dd768 := by
  have a : dd768.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY768 : Tall.Small yy768 := by
  have a : yy768.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan768 : Tall.Proof := (.done [4,8,4,1,8,1,8,4,4,8,1,8,4,8,8,8,4,4,4,4,12,8,4,4,4,8,1,1,4,1,1,4,4,1,4,4,4,16,1,4,4,4,4,2,8,8,12,4,4,4,4,4,8,4,4,8,8,4,4,2,4,4,16,8,4,16,4,4,8,4,4,4,4,4,4,2,4,4,4,4,4,4,4,1,1,1,4,4,4,4,8,1,1,1,1,8,1,8,2,1,2,1,2,1,1,2,2,8,4,4,4,4,8,2,8,8,16,4,2,8,2,2,2,1,1,2,2,1,3,1,2,1,1,2,8,1,2,2,1,1,2,4,8,2,2,2,8,8,2,8,8,8,8,8,4,8,1,8,2,8,2,8,2,2,8,2,8,2,8,1,1,2,1,1,2,1,1,2,1,2,1,2,4,4,4,2,4,4,2,2,1,1,8,8,8,12,4,8,4,8,4,2,4,4,8,1,4,4,1,2,2,8,8,1,4,1,1,1,2,1,8,8,2,1,1,2,1,4,4,4,1,1])
theorem col768 : Tall.check dd768 (yy768.take 232) 5 plan768 := by decide +kernel
theorem blockx768w0 : Blocked dd768 yy768 5 232 := terminal smallY768 (by decide +kernel) (Tall.checkSound smallD768 _ col768)
theorem thin768 : Thin dd768 yy768 5 := finalRows smallY768 blockx768w0
theorem limit768 : Span.Limit 12 5 Fast.src768 := Span.submitDirect iso768 Quick.cover768 thin768
#print axioms limit768
def dd769 : Bucket := Quick.dd769
def yy769 : Bucket := [64000103,156799559,64065607,64078343,42386027,50774635,59032171,38129843,172314803,172331187,21349171,38126387,54641459,54838067,54870835,62997299,63193907,54887219,64045363,151884339,155554355,156013107,54903347,63029811,63226419,58812755,50964819,59859283,63023187,172316819,4574995,38096659,38128403,172313363,172329747,54903571,64045843,172313875,155553043,54905107,5150307,64065635,54903587,34033091,172301507,21466435,50841923,23630453,60867189,57180789,57184373,23630645,57180981,57184565,137386709,170937045,36788437,169957589,170940629,40966357,40405845,23630677,57181013,53025109,56695125,57153877,53053781,56723797,57182549,53055829,56725845,57184597,136403861,169970581,7428757,39963285,40979093,40982677,170494741,153719573,56738581,170494853,7523973,41011845,61096761,61129321,86550313,137648841,6673201,19764017,23434033,23892785,23446321,40223537,52806449,54903601,56967985,56984369,40227121,56987953,57000241,153981489,57000497,59861329,3496849,136666001,137649041,170232721,7690897,40225425,7675665,6672145,7687953,7691025,153981713,57000721,57000737,3526529,7720577,7720705,52740718,11326054,23892582,61129318,50776486,7129894,40160038,40422182,23905062,56935206,57197350,23906598,56936742,57198886,139352614,19745222,52775366,53037510,137189574,170219718,170481862,153950406,56957126,153962694,2936646,7114566,23889734,23891270,19777862,52808006,53070150,56985926,50841990,36424070,52676998,19777926,52808070,53070214,153962886,153979270,57002118,7130886,40225542,57000710,57002246,35802746,44189306,52643962,21448890,155535546,155601082,2976314,137177658,36391482,137185850,170215994,170478138,170543674,19751482,153952826,153961018,19753018,23423034,40200250,52783162,54880314,53045306,56715322,23881786,56911930,57174074,153954362,56961082,153962554,56975418,84240618,85287146,61129322,54896746,50841706,52676714,52807786,56985706,21481642,36424234,56977450,56993834,57002026,10669682,44191346,36358770,44223090,44616306,36395122,44288114,52676722,60934258,36425842,17287602,34064818,50579890,50776498,50809266,50825650,172316850,21481650,50841778,54905010,6606642,40128306,44322610,46419762,2976562,2992946,3001138,6671154,40225586,38128434,7129906,40160050,40422194,40209202,19751730,19768114,19776306,23446322,40223538,53068594,23905074,56967986,56984370,19753266,19769650,52799794,21481778,23316786,19777842,23447858,23906610,56936754,57198898,56985906,13028914,137189938,139352626,44288562,40225330,153981490,57000498,153958450,56993842,23301458,50842002,6672146,57000722,11325026,50842018,7130914,40225570,57000738,57002274,153437084,153961244,19776396,153961356,153977740,153981580,50776500,7101236,7129908,40160052,40422196,7131956,23892788,23905076,23906612,56936756,57198900,139352628,8026164,136666004,170232724,153457556,52806548,50842004,7690900,40225428,57000596,57002132,137190164,153981716,57000724,137190276,153981828,84109560,2976568,19751736,50817336,19753272,137189944,153958456,56977464,109274456,85289192,57002280,50842032,36423794,44681330,53069938,53061938,36424242,44681778,56977466,56969274,56977434,56977458,57002034,57002130,56673077,57000753,56738609,56935217,56738610,56935218,57197362,56935220,57197364,57000752,35740117,52545877,35769237,169954197,169957781,39963413,56740117,36788689,36031377,170216337,170219921,40193809,40980241,40225553,57002257,36031282,36293426,39963442,40192818,44649266,52783410,53045554,36423986,52676914,40225074,53070130,56740146,56969522,52644306,44256594,36424018,52676946,53070162,52677010,52808082,40193810,40225554,57002258,53070164,36031380,170216340,170219924,52677012,52808084,40225556,57002260,36399416,52652344,52783416,53045560,56969528,40225584,57002288,54903603,50709299,54903091,50842034,50710962,50839986,57000754,52806450,54903602,50841906,57002290,52807986,54905138,57000242]
theorem iso769 : Span.HOK 12 Fast.src769 dd769 [] := by decide +kernel
theorem smallD769 : Tall.Small dd769 := by
  have a : dd769.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY769 : Tall.Small yy769 := by
  have a : yy769.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan769 : Tall.Proof := (.done [2,2,2,2,16,16,16,2,16,2,2,8,2,2,2,2,2,16,2,16,16,8,2,2,2,1,2,1,2,2,16,16,2,16,2,2,2,16,4,2,8,1,2,1,2,16,1,8,1,8,2,8,8,2,2,1,1,1,1,1,8,4,8,2,2,2,4,2,8,4,2,2,4,4,2,8,2,2,4,4,2,4,8,2,8,1,8,8,2,2,2,4,2,2,2,2,2,2,4,2,4,2,2,1,4,4,4,4,4,4,4,4,4,4,2,2,2,4,8,4,1,1,8,1,16,4,2,2,4,4,4,4,4,4,16,4,1,1,4,1,1,4,2,4,4,4,8,8,4,1,1,2,1,2,1,4,2,2,4,4,2,4,2,4,4,8,1,1,16,16,16,16,16,8,16,16,8,8,16,4,4,16,16,1,1,16,1,1,8,1,1,4,16,4,16,16,1,8,16,16,1,1,8,16,8,1,8,1,1,1,1,1,1,1,1,1,1,1,4,16,1,1,16,4,2,16,1,16,8,2,8,16,16,4,4,4,6,2,4,2,2,2,4,4,4,4,4,4,4,4,16,4,4,4,4,4,4,4,4,4,4,4,16,4,16,8,2,4,4,4,16,2,4,4,4,8,16,4,2,4,4,4,4,4,4,4,4,1,4,4,4,8,4,4,4,4,4,16,4,8,4,4,4,2,4,4,4,2,4,4,4,2,4,4,1,16,4,16,4,4,4,1,1,1,1,1])
theorem col769 : Tall.check dd769 (yy769.take 326) 5 plan769 := by decide +kernel
theorem blockx769w5 : Blocked dd769 yy769 5 326 := terminal smallY769 (by decide +kernel) (Tall.checkSound smallD769 _ col769)
def pool769 : ℕ := 0xd9704c868b9264325c9321b2e4990c1f24c868b8664325c3321b2e1990c1f06c860b9364307c9b21a2e0998c170ccc68b8666365c930132e5980d9524e0652d2703256938191b49c08ada4e06cb9228265cb14192e4ca0c8f265144ab328a254b94112e5ca0ca725506cb9224265cb12132a7890c9726486479324329c952191e4a908af25485469aa432349d21b2a4990d8724c86539264265c932191e49908af24c8652d2643256932154a59909952cc84c39664229cb32112e5990d9724444cb96222714f11132a788a895664544a9722225cb91118ace88d8724544c3962aa215995510a5ca88872e5464392aa22159d51b2e1980da30cd06c98668368c3321b261990d870cc86c98662361c3311b2e1988d830cd46cb9124365c8321b2b4190d95a0686ca9074365683a154e51908af28c86535264329c872154e43908af21c860f9360365c92828ab4741a0d95606cad07092d3838416ad1c04b5a4e060ed27012d6338016b59c140da3e125b270882d5b841b2e18a24b64c5105ab628365c8941b2e14a09972a500eab528307c994192e1ca24964e5144b17288255b9403d3c1a213968d06d19268364c9340b6649a05b30cd02d9266806cd334134659a09932cd00d9966806c5b3418364da24b64a3125b071892d438c096e1c624b50c7124a8738365c9221b2e19109972c880d99e44307c9a205667310d970c480cb9e24307c9920b1c6a90d96a0c925a7064365c232496c919099728c8547946484e5a32416ad19031b38c86cb1264368c9321b2649905b324c82cb926412dc9320b1e499051f24c864b526412da932096b4990d960cc86ca866416cc332194e19909970cc82cb866412dc332096d19904b58cc84cb1664268cb32132659901b32cc848b9664265cb32032e59900b72cc805b566402d6b3216227990a913cc84c89e64064cf321a2e4590c1f22c828f9164a4558b2183c4d90c1d26c860d9364303c9b2103e4d9041f26c8457a0e43a1c872191e4390a8f21c8456b0e42a8ca72151653908ab29c85449ce40a2ce721b2e4150d96a0a86cad05422bca2a0a3e4550d9621a864b90d4323c86a183e4350d16a1a874984d451560ea282b4750d9580e925a9074365283a496941d0da1a0e86c8d07416c683a1b0b41d0ca5a0e868ad074325683a132b41d0595a0e825ad07492d423a496911d04b588e94549474a294a3a512a51d20b528e8456947482d2a3a016b51d251922e928a917414748ba191a43d0a8919e84449cf4365c9061b2e18309972c180d99e0c365c886496c4c324b52618653930c325c986096e4c30c8f2618457930c307c9861b2c4a30ca7251864b928c12dc9460b646a305b21d180d91e8c02ccf46496a4630d94631925a318ca2958c6512ac6320b56318652938c32549c6096a4e3213968986d1924c364c9260b664930da30c986c9864c16cc326134659309932c980d9964c306c9a61d2613305b24998159a4cc324c26e03ae78081d73a0406b9f02365c3211b2e188a4b64c440eab6220754f11032e78881d47c444cb95220755a91512c5c8a0d16e4504ab7220355b911c8b4a88d9708c525b2462365c1311b2c898899744c46cb066236543311a2e1988c970cc44cb8662165c3310b6499885964cc425b2662065d33141a2d6494a29ca474984d23a44339138e54281cb3a15453170a361c315494c98aa8a62c544e2b12a2714a95130e54a81c56a55443172a8215b951b448aa8d86455465322aa36889551b0c4aa8ca625546d032aa36119551948caa8da20d542d126aa2688b551388c6aa8c16355442b1aa23158d5518256aa0c16b546d1226a36883350b4499a8da241d46d104ea3a0c2750b4493a8c1f250c28f1a86a451cc3103a6e18d170c8c7a320c604e96631a2e489a516344d48a9a263d143131a2e189a9162c4d48a9626245cb13122a78981173c4d48ab1263c1a8531c8b0a98c26a54c702d2a63c4c2331e0e1198d1708cd29924669459233486c9198f4504cc68b06663c443331e0a1998d150ccc6898666341c333122e19985170ccd48b2166a4550b3122e8598e1309ac60d84d6286c26b1e8e1038f46411d2b1248e3d09067
def bias769 : ℕ := 0x3ffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped769 : pool769 = values yy769 := by decide +kernel
theorem total769 : bias769 = high yy769 := by decide +kernel
theorem count769 : 415=yy769.length := by decide +kernel
def chartx769w4 : Bins := [labels 20 0xc40067003a0037002c002b00290024001b00120010000f000e0008000600050004000200010000,labels 11 0x142012a0092007700750070006e0057005200280003,labels 15 0x131012e012c011900760071006c006a006900680054004a00480036002a]
theorem inspectx769w4 : compactInspect dd769 pool769 bias769 415 36276274 332 2 326 5 chartx769w4 := by decide +kernel
theorem blockx769w4 : Blocked dd769 yy769 5 332 := singleStep smallD769 smallY769 shaped769 total769 count769 inspectx769w4 blockx769w5
def chartx769w3 : Bins := [labels 5 0x1420057005600280004,labels 5 0x12a0086004800360001]
theorem inspectx769w3 : compactInspect dd769 pool769 bias769 415 56969234 338 2 332 5 chartx769w3 := by decide +kernel
theorem blockx769w3 : Blocked dd769 yy769 5 338 := singleStep smallD769 smallY769 shaped769 total769 count769 inspectx769w3 blockx769w4
def chartx769w2 : Bins := [labels 14 0x143014200c3008f008c008b008a0057003a00390038002c002b001d,labels 3 0xc4008d0036]
theorem inspectx769w2 : compactInspect dd769 pool769 bias769 415 56673072 348 2 338 5 chartx769w2 := by decide +kernel
theorem blockx769w2 : Blocked dd769 yy769 5 348 := singleStep smallD769 smallY769 shaped769 total769 count769 inspectx769w2 blockx769w3
def chartx769w1 : Bins := [labels 30 0x1430142013f013a012b01130107010600d000c500c100b600b500ae00ac00ab00a6007b00790078005f005700560055005200300016000e000b000a,labels 35 0xc600c40065005a0059002d002c002a0029002800240023001c001b00180017001500140013001200110010000f000d000c0009000800070006000500040003000200010000,labels 33 0x140013901360131012e012a011e011d010d010b010800f300e100cb00c300bf00bc00b400b300b200aa00a900a8009f008f008d008a0086007a00760072006c004a,labels 16 0x125009300920091005b004f0047003e003d003600350034003300320031002f]
theorem inspectx769w1 : compactInspect dd769 pool769 bias769 415 35735824 401 1 348 5 chartx769w1 := by decide +kernel
theorem blockx769w1 : Blocked dd769 yy769 5 401 := singleStep smallD769 smallY769 shaped769 total769 count769 inspectx769w1 blockx769w2
def chartx769w0 : Bins := [labels 17 0x142012b012a00d500d100b100b000ad00a600a5016800700057004c004100370028,labels 26 0x13801350131012c008c008a008600760071006c006a0069006800520051004d004a015f0048003b003a003900380036015c0001,labels 4 0x6e01630160002f]
theorem inspectx769w0 : compactInspect dd769 pool769 bias769 415 50708786 415 2 401 5 chartx769w0 := by decide +kernel
theorem blockx769w0 : Blocked dd769 yy769 5 415 := singleStep smallD769 smallY769 shaped769 total769 count769 inspectx769w0 blockx769w1
theorem thin769 : Thin dd769 yy769 5 := finalRows smallY769 blockx769w0
def omit769 : Bucket := []
def perm769 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,401,11,402,12,13,14,15,16,17,403,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,338,52,53,348,54,55,56,57,58,59,60,61,62,63,64,65,349,66,67,68,69,70,71,72,350,351,73,352,74,75,76,77,353,78,79,80,354,81,82,83,84,85,86,87,88,89,90,91,92,339,93,94,95,340,341,96,97,98,99,100,101,102,355,103,104,105,106,356,357,107,358,108,109,110,111,112,359,360,113,361,114,115,362,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,332,183,184,185,186,187,188,189,190,191,192,193,333,194,334,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,326,214,215,327,328,216,217,218,404,219,220,405,221,222,223,406,224,225,226,227,228,229,230,231,232,233,234,235,236,363,237,364,365,238,239,240,366,367,241,242,243,244,245,407,246,408,409,247,342,248,343,344,249,250,251,368,369,252,253,329,254,410,370,255,371,256,257,411,372,412,413,373,374,258,259,260,375,261,414,262,263,264,330,265,266,331,267,268,269,335,270,336,376,377,271,378,379,380,272,381,382,337,273,383,384,274,385,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,345,346,295,296,297,298,299,386,300,387,388,301,302,303,389,304,390,391,305,306,307,308,309,392,310,311,393,312,313,314,315,316,317,394,395,318,396,397,398,319,320,321,322,323,324,325,399,347,400]
theorem choice769 : Span.exactList Quick.yy769 omit769 yy769 perm769 := by decide +kernel
theorem limit769 : Span.Limit 12 5 Fast.src769 := by
  apply Span.submit iso769 Quick.cover769 smallY769 choice769 thin769
  simp [omit769]
#print axioms limit769
def dd770 : Bucket := Quick.dd770
def yy770 : Bucket := Quick.yy770
theorem iso770 : Span.HOK 12 Fast.src770 dd770 [] := by decide +kernel
theorem smallD770 : Tall.Small dd770 := by
  have a : dd770.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY770 : Tall.Small yy770 := by
  have a : yy770.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan770 : Tall.Proof := (.done [1,8,8,8,8,1,8,8,8,8,8,8,4,2,8,1,2,2,2,1,4,8,8,8,4,8,8,2,16,8,8,8,16,16,8,16,16,16,16,16,4,16,4,4,4,4,4,8,8,2,2,1,1,1,8,1,16,16,1,16,1,8,16,4,4,2,16,1,1,3,1,2,1,1,1,1,1,1,1,1,1,2,1,1,4,16,8,8,8,4,2,8,16,4,4,16,1,2,1,1,1,16,1,8,16,8,2,1,16,4,1,8,8,4,1,2,4,2,2,2,6,2,4,2,2,2,4,4,2,2,1,2,1,2,2,4,2,2,2,4,1,1,1,16,2,2,4,4,1,1,1,2,16,16,2,16,4,2,2,2,4,2,2,4,12,8,4,8,8,8,4,4,4,8,4,4,8,2,2,4,8,4,8,16,1,3,1,1,1,2,2,1,1,1,1,2,2,2,1,1,1,1,16,4,1,16,2,4,2,2,10,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,4,2,2,2,6,2,4,2,4,16,18,2,2,2,2,2,2,16,2,16,2,4,16,1,2,2,16,2,2,2,1,1,1,1,2,2,2,1,2,2,2,4,1,16,2,2,2,2,2,2,1,4,2,1,2,3,1,1,1,1,1,4,1,1,2,1,1,16,4,2,1,1,1,1,4,4,1,1,2,2,4,2,2,1,1,2,2,2,2,2,2,2,4,1,1,1,1,1,2,2,4,16,2,2,1,1,1,2,1,3,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,2,1])
theorem col770 : Tall.check dd770 (yy770.take 355) 5 plan770 := by decide +kernel
theorem blockx770w0 : Blocked dd770 yy770 5 355 := terminal smallY770 (by decide +kernel) (Tall.checkSound smallD770 _ col770)
theorem thin770 : Thin dd770 yy770 5 := finalRows smallY770 blockx770w0
theorem limit770 : Span.Limit 12 5 Fast.src770 := Span.submitDirect iso770 Quick.cover770 thin770
#print axioms limit770
def dd771 : Bucket := Quick.dd771
def yy771 : Bucket := Quick.yy771
theorem iso771 : Span.HOK 12 Fast.src771 dd771 [] := by decide +kernel
theorem smallD771 : Tall.Small dd771 := by
  have a : dd771.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY771 : Tall.Small yy771 := by
  have a : yy771.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan771 : Tall.Proof := (.done [4,2,2,2,2,2,2,2,2,2,2,2,1,4,4,2,2,1,1,2,2,1,2,2,2,8,2,2,2,2,2,2,1,2,2,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,2,4,4,16,1,2,2,1,2,2,2,1,1,1,2,2,2,2,2,2,2,2,2,2,8,4,8,8,8,2,8,8,8,8,8,1,4,8,8,8,8,4,4,16,1,4,1,1,8,8,8,16,8,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,1,16,1,1,1,16,4,4,1,1,1,1,1,8,16,8,8,8,8,16,4,2,2,2,4,4,2,2,4,1,8,8,16,4,4,4,2,2,8,16,2,2,2,2,2,1,3,2,1,8,1,2,2,1,2,2,2,2,2,16,2,1,1,1,1,1,1,2,2,2,1,2,2,2,8,1,1,16,16,1,1,8,16,16,16,16,16,4,4,4,4,8,4,16,4,16,1,4,16,8,16,2,1,2,16,8,8,16,4])
theorem col771 : Tall.check dd771 (yy771.take 239) 5 plan771 := by decide +kernel
theorem blockx771w0 : Blocked dd771 yy771 5 239 := terminal smallY771 (by decide +kernel) (Tall.checkSound smallD771 _ col771)
theorem thin771 : Thin dd771 yy771 5 := finalRows smallY771 blockx771w0
theorem limit771 : Span.Limit 12 5 Fast.src771 := Span.submitDirect iso771 Quick.cover771 thin771
#print axioms limit771
def dd772 : Bucket := Quick.dd772
def yy772 : Bucket := Quick.yy772
theorem iso772 : Span.HOK 12 Fast.src772 dd772 [] := by decide +kernel
theorem smallD772 : Tall.Small dd772 := by
  have a : dd772.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY772 : Tall.Small yy772 := by
  have a : yy772.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan772 : Tall.Proof := (.done [2,2,2,2,2,1,2,8,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,4,2,2,2,1,1,1,1,1,1,1,1,1,1,2,3,2,2,1,1,1,1,1,1,2,1,1,1,16,1,1,2,1,1,1,1,1,2,1,1,16,2,2,16,8,4,4,1,1,2,2,2,2,2,2,4,4,2,2,2,4,8,2,8,1,1,8,1,3,1,16,1,2,1,1,8,1,1,1,1,1,1,1,1,8,1,1,1,8,1,8,8,1,2,1,8,8,2,8,2,2,2,1,1,2,2,2,2,8,16,8,16,8,4,4,4,4,12,4,16,16,2,4,1,2,4,16,4,4,16,8,8,4,2,4,4,4,4,4,2,2,4,4,8,4,2,4,4,8,2,2,2,2,2,8,1,1,1,1,16,16,16,16,16,8,8,1,1,1,1,1,1,1,2,16,1,16,2,16,2,2,1,8,8,8,8,8,8,8,8,8,1,1,8,8,8,4,4,2,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,2,6,2,2,4,2,4,2,2,2,2,2,2,4,2,4,2,2,16,2,2,2,16,2,8,4,8,2,2,2,2,16,8,2,2,4,16,4,8,4,4,1,1,1,1,1,1,1,1,1,1,4,4,8,2,4])
theorem col772 : Tall.check dd772 (yy772.take 306) 5 plan772 := by decide +kernel
theorem blockx772w0 : Blocked dd772 yy772 5 306 := terminal smallY772 (by decide +kernel) (Tall.checkSound smallD772 _ col772)
theorem thin772 : Thin dd772 yy772 5 := finalRows smallY772 blockx772w0
theorem limit772 : Span.Limit 12 5 Fast.src772 := Span.submitDirect iso772 Quick.cover772 thin772
#print axioms limit772
def dd773 : Bucket := Quick.dd773
def yy773 : Bucket := Quick.yy773
theorem iso773 : Span.HOK 12 Fast.src773 dd773 [] := by decide +kernel
theorem smallD773 : Tall.Small dd773 := by
  have a : dd773.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY773 : Tall.Small yy773 := by
  have a : yy773.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan773 : Tall.Proof := (.done [4,1,2,1,8,2,2,1,2,2,2,2,2,2,2,2,2,1,1,1,1,1,8,1,8,8,16,16,8,4,1,1,1,1,1,2,2,2,8,1,1,8,1,4,1,1,2,1,1,1,1,1,1,1,1,2,8,4,8,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,2,4,4,1,1,2,1,2,2,2,2,2,4,8,4,2,8,2,4,4,4,4,2,2,2,4,2,1,2,4,8,4,4,4,8,8,8,8,8,16,4,4,4,4,4,8,8,2,2,2,2,2,2,2,2,2,2,2,2,1,2,4,4,2,2,2,4,4,4,2,4,4,4,4,4,4,4,4,4,2,2,2,2,4,4,2,2,1,2,2])
theorem col773 : Tall.check dd773 (yy773.take 184) 5 plan773 := by decide +kernel
theorem blockx773w0 : Blocked dd773 yy773 5 184 := terminal smallY773 (by decide +kernel) (Tall.checkSound smallD773 _ col773)
theorem thin773 : Thin dd773 yy773 5 := finalRows smallY773 blockx773w0
theorem limit773 : Span.Limit 12 5 Fast.src773 := Span.submitDirect iso773 Quick.cover773 thin773
#print axioms limit773
def dd774 : Bucket := Quick.dd774
def yy774 : Bucket := Quick.yy774
theorem iso774 : Span.HOK 12 Fast.src774 dd774 [] := by decide +kernel
theorem smallD774 : Tall.Small dd774 := by
  have a : dd774.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY774 : Tall.Small yy774 := by
  have a : yy774.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan774 : Tall.Proof := (.done [8,1,1,1,4,8,2,2,16,2,16,8,8,2,2,2,2,2,8,2,16,2,6,2,4,4,2,2,6,2,4,2,2,2,4,4,2,2,2,4,2,8,2,2,2,2,4,2,2,2,2,16,2,2,2,4,2,4,2,2,2,4,2,2,2,2,4,2,16,2,2,2,4,1,1,4,4,4,4,4,1,1,2,2,8,8,2,4,4,4,4,2,4,8,2,2,2,2,2,8,2,2,2,2,2,2,2,2,2,8,4,1,1,1,4,4,2,2,2,2,2,2,2,2,16,2,4,4,2,2,4,2,1,1,1,1,1,2,4,1,1,1,1,9,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,8,8,1,2,2,4,4,12,4,4,4,4,4,4,4,4,4,16,2,2,2,2,2,2,2,2,1,16,4,6,2,4,2,2,2,4,2,4,2,2,16,16,2,2,4,4,2,2,2,2,8,16,2,2,4,1,5,1,1,1,1,1,1,1,1,1,1,4,4,4,4,12,4,4,4,4,4,4,1,2,2,4,4,4,2,8,4,8,2,16,4,1,1,1,1,1,1,1,4,16,16,16,1,2,4,8,1,1,1,4,1,1,1,4,1,1,2,4,4,1,1,1,1,1,1,4,4,8,8,4,4,1,4,4,1,2,2,4,4,1,4,4,1,1,1,8,8,4,4,1,8,8,1,1,1,1,1,2,8,1,1,2,8,1,8,1,1,4,2,1,1,4,1,8,8,4,4])
theorem col774 : Tall.check dd774 (yy774.take 351) 5 plan774 := by decide +kernel
theorem blockx774w0 : Blocked dd774 yy774 5 351 := terminal smallY774 (by decide +kernel) (Tall.checkSound smallD774 _ col774)
theorem thin774 : Thin dd774 yy774 5 := finalRows smallY774 blockx774w0
theorem limit774 : Span.Limit 12 5 Fast.src774 := Span.submitDirect iso774 Quick.cover774 thin774
#print axioms limit774
def dd775 : Bucket := Quick.dd775
def yy775 : Bucket := Quick.yy775
theorem iso775 : Span.HOK 12 Fast.src775 dd775 [] := by decide +kernel
theorem smallD775 : Tall.Small dd775 := by
  have a : dd775.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY775 : Tall.Small yy775 := by
  have a : yy775.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan775 : Tall.Proof := (.done [1,1,1,1,1,8,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,16,16,16,8,8,1,1,8,16,8,1,1,1,1,1,1,1,1,1,1,4,1,4,1,1,1,1,1,16,1,1,1,1,2,1,1,1,1,2,4,4,2,2,2,2,2,2,2,10,16,2,2,2,2,2,2,2,2,8,2,2,1,1,1,2,18,2,2,2,2,2,2,2,2,2,16,2,16,16,2,16,2,1,2,8,8,8,8,8,8,8,8,8,4,4,8,2,1,2,2,2,8,8,8,2,2,2,2,2,2,4,4,2,8,2,4,2,2,4,8,8,4,8,1,2,2,2,8,2,2,1,1,1,8,2,2,2,2,8,8,2,4,2,16,4,8,8,8,2,16,2,2,2,2,4,4,4])
theorem col775 : Tall.check dd775 (yy775.take 187) 5 plan775 := by decide +kernel
theorem blockx775w0 : Blocked dd775 yy775 5 187 := terminal smallY775 (by decide +kernel) (Tall.checkSound smallD775 _ col775)
theorem thin775 : Thin dd775 yy775 5 := finalRows smallY775 blockx775w0
theorem limit775 : Span.Limit 12 5 Fast.src775 := Span.submitDirect iso775 Quick.cover775 thin775
#print axioms limit775
end Ribbon
