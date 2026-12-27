import Simples
import FamilyLists
import ScreenGroup17
import ScreenGroup18
import ScreenGroup19
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd141 : Bucket := Quick.dd141
def yy141 : Bucket := Quick.yy141
theorem iso141 : Span.HOK 12 Fast.src141 dd141 [] := by decide +kernel
theorem smallD141 : Tall.Small dd141 := by
  have a : dd141.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY141 : Tall.Small yy141 := by
  have a : yy141.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan141 : Tall.Proof := (.done [16,1,8,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,8,4,4,2,16,16,16,16,16,16,6,2,4,16,2,16,4,4,2,16,2,2,16,16,2,2,2,8,4,2,4,16,16,16,16,16,16,16,8,8,8,8,8,8,8,8,8,8,8,16,4,16,8,2,2,2,2,2,2,2,2,2,16,16,16,16,2,8,2,10,2,8,8,8,2,2,2,2,2,8,1,16,1,16,16,16,16,4,8,1,16,16,2,2,8,8,8,1,2,2,2,8,2,2,2,2,2,2,2,4,1,1,2,8,2,2,8,1,1,1,1,2,2,8,16,2,2,4,2,2,4,2,4])
theorem col141 : Tall.check dd141 (yy141.take 165) 5 plan141 := by decide +kernel
theorem blockx141w0 : Blocked dd141 yy141 5 165 := terminal smallY141 (by decide +kernel) (Tall.checkSound smallD141 _ col141)
theorem thin141 : Thin dd141 yy141 5 := finalRows smallY141 blockx141w0
theorem limit141 : Span.Limit 12 5 Fast.src141 := Span.submitDirect iso141 Quick.cover141 thin141
#print axioms limit141
def dd142 : Bucket := Quick.dd142
def yy142 : Bucket := Quick.yy142
theorem iso142 : Span.HOK 12 Fast.src142 dd142 [] := by decide +kernel
theorem smallD142 : Tall.Small dd142 := by
  have a : dd142.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY142 : Tall.Small yy142 := by
  have a : yy142.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan142 : Tall.Proof := (.done [8,4,12,4,8,4,4,12,4,4,16,4,4,12,4,4,4,4,4,4,8,4,4,4,8,8,8,2,2,2,1,1,4,2,2,4,4,1,1,1,4,4,1,2,3,1,1,1,1,2,2,2,1,2,1,1,1,1,2,1,16,8,8,4,4,4,8,1,1,1,1,1,1,1,16,1,1,1,1,1,8,4,2,2,4,4,4,8,1,8,2,2,4,4,4,4,1,8,8,8,2,2,16,2,8,2,16,16,1,2,16,8,8,1,2,2,2,4,1,1,1,4,4,2,2,8,8,8,4,16,4,2,8,8,1,1,2,1,1,1,1,1,1,16,1,8,1,3,1,1,1,1,1,1,1,1,8,1,8,8,4,8,2,8,8,16,16,16,16,16,16,16,1,2,1,16,1,16,2,1,2,1,16,16,4,4,4,2,2,2,2,2,2,1,2,1,2,2,2,16,2,4,4,4,4,8,2,16,16,16,4,8,8,4,2,8,16,2,2,2,2,2,2,8,1,8,16,1,8,4,16,1,4,2])
theorem col142 : Tall.check dd142 (yy142.take 234) 5 plan142 := by decide +kernel
theorem blockx142w0 : Blocked dd142 yy142 5 234 := terminal smallY142 (by decide +kernel) (Tall.checkSound smallD142 _ col142)
theorem thin142 : Thin dd142 yy142 5 := finalRows smallY142 blockx142w0
theorem limit142 : Span.Limit 12 5 Fast.src142 := Span.submitDirect iso142 Quick.cover142 thin142
#print axioms limit142
def dd143 : Bucket := Quick.dd143
def yy143 : Bucket := [136938559,137905247,153633887,154666079,3785759,20038687,20497439,154682399,154698783,201557295,68124975,202080559,202277167,137069615,204047407,204145711,203853871,204177455,86639951,154682447,152732751,87343183,153321871,153325711,86213903,153322767,204177679,153363799,160453719,27837527,154698839,28364887,11826199,28398615,69641319,201733415,209859879,209990951,68125991,203830311,204178471,203568455,203826503,87336007,153325959,77902599,203830535,204047419,28360923,27837531,91504731,13259883,202081579,101679403,204178475,101695531,77779147,152716619,13786187,143809611,155343947,156376139,140137547,153769035,85180811,77844619,209947915,204178699,101695755,13851659,156392459,13880331,13883403,201952563,27840723,61362387,61391059,51668307,87303507,176964947,91512915,28419347,87139603,94479635,86692035,143285571,151674179,159931715,152720707,152722499,172177795,204181891,143351043,13858051,137069629,153322557,153781309,23205549,202081581,204178477,153322893,204178701,91541517,19571829,159917877,153757013,86680677,86672505,204178489,28361945,28427417,156392521,101590385,86680689,101655857,51013073,1688702,153177182,70300270,101679406,204145998,153181262,153295950,87150670,52777614,176964950,153181270,28430422,101647718,204180550,70363258,28426458,74541146,87124058,91252826,91512922,101163434,85156298,77844682,86233290,94490826,13851722,153312330,28400714,156392522,80065162,154688594,143351106,3712636,20457084,19571836,154674748,154674780,24404572,86680684,153757516,63984244,52192372,69969016,85173368,86221944,87139448,86680696,28427480,91514968,85173672,101655920,34563536,52192720,154158175,28333143,154162263,20210775,28361815,154682462,28398678,28427350,28427287,28430359,28426395,28427291,139615307,140139587,156392515,19448927,153650271,20497487,153781327,154698831,19563645,153781341,86672493,152585311,20497495,154682455,154682459,52184403,152591443,154686547,154682461,18507217,51930577,52192593,152722513,3720287,19973215,137921631,154174559,20497499,28361819,154698843,3769470,3785822,20038750,70356090,70362234,87139418,28427354,69895279,204112943,86672463,204112975,69960975,86672655,18400351,152601695,20497501,152732765,154698845,20497502,154698846,18523260,20489340,86364175,87150607,87347215,86167755,94425291,86691915,86233227,94490763,91541515,156392523,156388427,67863855,202081583,69960751,202081327,69960814,202081582,154162255,87085135,22174795,152198219,30432331,156261451,160455755,152720459,156390475,154686539,156391499,134972719,201950511,202016047,202048815,153748815,204080463,137069839,202081551,204047631,153781519,204113167,204145935,143410519,151799127,159925591,202081575,202278183,204178695,20481119,154698847,154697823,20497503,20464735,154682463,20496479,154681439,204178479,203654191,204178703,203654415,204178447,204178478,203656270,204178510,204178702]
theorem iso143 : Span.HOK 12 Fast.src143 dd143 [] := by decide +kernel
theorem smallD143 : Tall.Small dd143 := by
  have a : dd143.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY143 : Tall.Small yy143 := by
  have a : yy143.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan143 : Tall.Proof := (.done [8,2,2,2,8,4,8,8,8,1,1,1,1,8,8,4,16,8,4,8,4,16,1,1,4,1,1,16,2,2,2,16,2,16,16,8,1,1,1,8,1,8,1,1,1,16,8,1,16,2,16,4,1,1,4,1,4,8,4,4,4,4,4,4,4,4,4,1,1,4,4,1,4,1,16,2,2,2,16,2,16,16,16,8,16,2,2,2,2,4,1,1,4,4,8,1,8,8,8,8,1,1,16,8,2,8,8,8,1,2,4,4,2,8,8,2,2,2,16,1,1,16,4,16,16,2,2,16,1,1,16,16,16,16,16,16,1,4,4,4,4,4,4,4,4,16,2,2,16,8,8,16,8,16,8,2,2,8,8,8,16,16,8,2,16,1,2,2,2])
theorem col143 : Tall.check dd143 (yy143.take 169) 5 plan143 := by decide +kernel
theorem blockx143w16 : Blocked dd143 yy143 5 169 := terminal smallY143 (by decide +kernel) (Tall.checkSound smallD143 _ col143)
def pool143 : ℕ := 0x615c28730ae1139847189cc2b842e615c207b08e143d8570a1ec23842f615c217a4e1017c27180be938445f09c222f84e3117d27100be938845f09c422fb0ae141d81d0a4ec0b85274c422aba431155d1188aaec2b050f6154287a4aa143d8530a1ec0b850f415c287b0a8153d2540a9ec0b052f6054297b02614bd0170a5e952584b49c2a25a549512d234a8969905c4b4a82e258741712d224b8961525c4b2986827a4c1513d8170a5c42b846e605c21790ae10bd8170a5e40b852f4a92625a549712cae9a0165a1d08b291e84594ab412cb41a196522d0cb29a680794c7403ca4ba01e138a47c08d523e24e2117827188bc938845d48d422e84e3117523108be118c45f295428790ae143d855089e52a844f615421790aa11bc36388b4531a45a218d23d10c631e826388bc039c45e01cc23f24e2116c36188b6138c45b498422fa0e2117c26188be038c45f48d2e288c719544630cba211a65d149c222ea4e1514d230b8a631c455349c222da4e1115c27188ae918445f2954236a4aa117425508fa938844f495422784e3113d25108be128c45f4a92e21a169710d0a4b8961b1c41b0d8e04d86c7405c363882e1b1c4560d8aa2b24e1117836188ae13464574982a2b86c1515d26088be31c65d0107b2e8183c95c0a274b5057468580d8e26c14aa91e0a6348f0523a478289d23c10ae91e0638c8e83d0527449513a614aa91b02e8c4b8938265c49c131e04aa91f02704cf8038a67c445aea124e1714898b65149525c4a0d8ae25248d71281a6b8945a1d0ca291e865128f4328a26c394607a1aa2ba302d15c1a168a62d0b4471685a0d8e06d10c6a1e9857188c60f05660d8e82b248571595188aac325528e298e827248c7139242b89cc2b054e307c09710c2c9b924298bc019c47e18532e8983c94c4a5548e260e25714a92e2486c7126436189b2c2b8439295423c94aa91952544aaa9882735095523a95d340358570a1a923858d615c216b02e14b42c42d5a92a843d491c21ea0ae10f41a6ea0688b5d03615c8c1a90ce60d234b88691a55434c42ea1a429750d114ba8652ad0c32d0d28994c6944c3634a26574605354622a994d0954c628caa63a8c0d31d4286986a3434d8131a660d3d80b069e605a549702c1a6b81660fc10b615c285b20e342c947a116513c18b4952a25a169512d2a438969425c4b4492e258349712d2348a964a2d0cb307e015b0ae10acc1f0256c0b852b0652a3595d1016c35188b61b0c0db614c21db098d41c949660e923918729a5223b098951d8446a8ec2b84276131a13903e149d9086a4ec8235276031a93909a919c362a82e0b474170d8682ba4e2115c35188ae990545749212abb0ae043d2470a1e523850f491c847a48e063ca69809e91a844f49c222794a8153d857005ec26902f6158217b0a610bd057085ec0e812f605c097903e04bd8070a5e938841f49c220f84e3107c263883e039c41f49c022fa4a1117d07088be829843f
def bias143 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffff9ffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped143 : pool143 = values yy143 := by decide +kernel
theorem total143 : bias143 = high yy143 := by decide +kernel
theorem count143 : 296=yy143.length := by decide +kernel
def chartx143w15 : Bins := [labels 16 0xa50091008800820077005b005a00480042004100370035002d0010000c000a,labels 14 0x9b009a006c006a00650064006300620061003d0034001a0011000b,labels 4 0x89007200440040]
theorem inspectx143w15 : compactInspect dd143 pool143 bias143 296 19940438 177 2 169 5 chartx143w15 := by decide +kernel
theorem blockx143w15 : Blocked dd143 yy143 5 177 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w15 blockx143w16
def chartx143w14 : Bins := [labels 15 0xa800a700a60088008000780077007300720070006a0044003700350025,labels 16 0x930081006c006500630062005e005a00560055003d0034000c000b000a0009,labels 14 0x9e009d009b009a00940090007600690061003c0033002600240023]
theorem inspectx143w14 : compactInspect dd143 pool143 bias143 296 28426259 181 2 177 5 chartx143w14 := by decide +kernel
theorem blockx143w14 : Blocked dd143 yy143 5 181 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w14 blockx143w15
def chartx143w13 : Bins := [labels 13 0xa100a0008c0088007c006500640063005f002d001a00160011,labels 24 0xa600a500a2009f009e009d009b009a00960077007200710070006b006a0068006700620060005e0035000c000b000a,labels 7 0xa800a30097009500940083004c,labels 2 0x82006c]
theorem inspectx143w13 : compactInspect dd143 pool143 bias143 296 139615299 184 1 181 5 chartx143w13 := by decide +kernel
theorem blockx143w13 : Blocked dd143 yy143 5 184 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w13 blockx143w14
def chartx143w12 : Bins := [labels 12 0xa6009c0093008000af007e007d007c004d002500240023,labels 12 0x91008900880087008600850084005d005a005000480040,labels 4 0xa800a700a400b7]
theorem inspectx143w12 : compactInspect dd143 pool143 bias143 296 19432525 192 2 184 5 chartx143w12 := by decide +kernel
theorem blockx143w12 : Blocked dd143 yy143 5 192 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w12 blockx143w13
def chartx143w11 : Bins := [labels 17 0xa4009c009b0099008d008b00870086007c007b006100540051004c004b004a0027,labels 35 0x93008a00810080007800770064005f005b005a004400420041003800370035002e002d002c002a00290025002400230022001a00190018001700160011000c000b000a0009,labels 14 0xa5009a0091008c0089008800850084008300820076005300520010,labels 2 0x7f007a]
theorem inspectx143w11 : compactInspect dd143 pool143 bias143 296 18367569 204 1 192 5 chartx143w11 := by decide +kernel
theorem blockx143w11 : Blocked dd143 yy143 5 204 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w11 blockx143w12
def chartx143w10 : Bins := [labels 10 0x9c006600b7005900b600580050004b0037002c,labels 16 0x9100880080007700720068005a0035002d0026002500240023000c000b000a,labels 11 0x930089005d005c005b005700560055004800440040]
theorem inspectx143w10 : compactInspect dd143 pool143 bias143 296 3179610 218 2 204 5 chartx143w10 := by decide +kernel
theorem blockx143w10 : Blocked dd143 yy143 5 218 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w10 blockx143w11
def chartx143w9 : Bins := [labels 3 0x91007f005a,labels 6 0xa800a700a4009d009c0099]
theorem inspectx143w9 : compactInspect dd143 pool143 bias143 296 69895183 224 2 218 5 chartx143w9 := by decide +kernel
theorem blockx143w9 : Blocked dd143 yy143 5 224 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w9 blockx143w10
def chartx143w8 : Bins := [labels 23 0x9100880080007c0072005b005a0044004100370035002e002d002c002a00290027002600250024002300160010,labels 10 0x6100b700b600540050004b0046004000280017,labels 9 0x930089005d005c00570056005500480045]
theorem inspectx143w8 : compactInspect dd143 pool143 bias143 296 18383964 233 2 224 5 chartx143w8 := by decide +kernel
theorem blockx143w8 : Blocked dd143 yy143 5 233 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w8 blockx143w9
def chartx143w7 : Bins := [labels 15 0x93008d00810080005d005c005a00b60055004f00c40049002600240023,labels 20 0xa800a700a6009e009900e8009600e700940088007d007400ca00c9007300c8007000680067004d,labels 10 0x9d009b00980097009500770072006900620025,labels 1 0xe3]
theorem inspectx143w7 : compactInspect dd143 pool143 bias143 296 86036491 242 1 233 5 chartx143w7 := by decide +kernel
theorem blockx143w7 : Blocked dd143 yy143 5 242 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w7 blockx143w8
def chartx143w6 : Bins := [labels 9 0xa600880077007200710070006a0067005b,labels 10 0x91008c0083007f007c007b004c004b004a002d,labels 1 0x76]
theorem inspectx143w6 : compactInspect dd143 pool143 bias143 296 156388427 244 2 242 5 chartx143w6 := by decide +kernel
theorem blockx143w6 : Blocked dd143 yy143 5 244 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w6 blockx143w7
def chartx143w5 : Bins := [labels 16 0x91008c0087008600850084006f005a0050004b004a00f100f000ed00b30030,labels 8 0xa800a4009c00cb00ca00c90073004d,labels 7 0x99008300c80051004c0032001f]
theorem inspectx143w5 : compactInspect dd143 pool143 bias143 296 67863598 250 2 244 5 chartx143w5 := by decide +kernel
theorem blockx143w5 : Blocked dd143 yy143 5 250 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w5 blockx143w6
def chartx143w4 : Bins := [labels 18 0x9b009300910080007700720068005c005a004f002d002a002700260025002400230022,labels 24 0xa800a400a1009e00e800e7009400880087008600850084008300d7007d00740073007100670053005200510049001b,labels 24 0xa500a2009f009800d80081007800f900e600e500d30070006c006a006500640063006200610060005e005b002e0028,labels 24 0xa700a600a300a0009d009a0099009700960095008900d9008200d600b000f800ae00d500d400750069005f004c001d]
theorem inspectx143w4 : compactInspect dd143 pool143 bias143 296 17846347 261 1 250 5 chartx143w4 := by decide +kernel
theorem blockx143w4 : Blocked dd143 yy143 5 261 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w4 blockx143w5
def chartx143w3 : Bins := [labels 27 0xa800a700a600a400a300a200a100a0009f009d009c009a00990098009700e8009600e7009500940087008400d900d700d6006d0032,labels 31 0x910090008f008e008d008c008b008a0086007f007c007b006f006e0061005a005000f1004800f000ef00410040010400ed00ec003800b200ea00e90017,labels 14 0xa5009e00890088008500d8008300820076005f00b3003000150010,labels 4 0x66001f00eb00fb]
theorem inspectx143w3 : compactInspect dd143 pool143 bias143 296 134743303 279 1 261 5 chartx143w3 := by decide +kernel
theorem blockx143w3 : Blocked dd143 yy143 5 279 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w3 blockx143w4
def chartx143w2 : Bins := [labels 9 0x9300910090008d0089005d005a00240023,labels 8 0xa700a600a500880073007200700025]
theorem inspectx143w2 : compactInspect dd143 pool143 bias143 296 20480095 282 2 279 5 chartx143w2 := by decide +kernel
theorem blockx143w2 : Blocked dd143 yy143 5 282 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w2 blockx143w3
def chartx143w1 : Bins := [labels 8 0x9300910090008d0089005a00240023,labels 8 0xa700a600a500880073007200700025]
theorem inspectx143w1 : compactInspect dd143 pool143 bias143 296 20463711 287 2 282 5 chartx143w1 := by decide +kernel
theorem blockx143w1 : Blocked dd143 yy143 5 287 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w1 blockx143w2
def chartx143w0 : Bins := [labels 9 0x9900910068004f004d004c004b004a001f,labels 11 0xa400cb00ca00c9007300c8006f005700c500c40104,labels 5 0xa800a7009d009c0050]
theorem inspectx143w0 : compactInspect dd143 pool143 bias143 296 203654158 296 2 287 5 chartx143w0 := by decide +kernel
theorem blockx143w0 : Blocked dd143 yy143 5 296 := singleStep smallD143 smallY143 shaped143 total143 count143 inspectx143w0 blockx143w1
theorem thin143 : Thin dd143 yy143 5 := finalRows smallY143 blockx143w0
def omit143 : Bucket := []
def perm143 : Bucket := [0,204,282,224,184,205,283,284,1,192,2,169,279,280,206,225,185,207,3,285,286,281,4,5,6,7,8,218,244,245,261,9,262,263,264,10,11,12,246,287,13,247,288,14,219,15,16,17,18,265,266,250,186,19,20,220,187,221,188,251,21,22,23,222,289,267,268,24,25,290,269,223,270,271,272,26,291,233,234,235,27,273,274,275,170,171,28,172,193,29,173,194,30,31,32,33,177,178,34,35,36,37,38,276,277,39,40,41,42,43,44,45,46,278,47,48,208,49,209,195,210,50,179,180,51,52,53,54,55,56,236,237,57,58,252,242,181,59,253,60,254,255,256,61,243,62,257,63,258,259,260,238,64,65,239,240,66,67,68,69,70,71,72,241,73,74,75,76,77,78,196,79,197,198,80,81,82,83,84,85,86,87,88,182,89,183,90,91,92,93,189,94,95,96,226,199,227,190,228,191,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,200,115,201,202,203,116,211,117,212,213,229,174,230,118,248,249,119,292,120,121,122,293,294,123,124,295,125,126,175,176,127,128,129,214,215,130,131,216,217,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,231,150,232,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168]
theorem choice143 : Span.exactList Quick.yy143 omit143 yy143 perm143 := by decide +kernel
theorem limit143 : Span.Limit 12 5 Fast.src143 := by
  apply Span.submit iso143 Quick.cover143 smallY143 choice143 thin143
  simp [omit143]
#print axioms limit143
def dd144 : Bucket := Quick.dd144
def yy144 : Bucket := [19272143,19304655,84316367,86282447,27660495,153229647,153258319,19304783,153260367,153391439,27660623,27693135,27563095,86283351,94409815,27690071,90452119,10687719,2307495,136521127,136524199,205729959,23498951,88510663,90476743,10689863,19305799,27661639,159586631,27694151,6762887,21442951,155398535,155529607,23474567,160051371,70566603,90190515,160116899,7131843,8176323,8180291,155396995,6763395,21443459,23475075,155545987,35796205,52696013,86250445,103027661,52565453,52826573,23343821,90452685,73675469,86258381,88355533,90190541,73700045,103060173,105157325,106992333,90444493,73704141,90448589,107250381,52573389,23474381,40251597,52834509,54931661,88486093,105263309,56766669,56897741,90452173,107229389,23498957,40276173,52859085,54956237,88510669,105287885,56791245,56922317,90476749,107253965,23503053,40280269,52863181,54960333,88514765,105291981,56795341,56926413,90480845,107258061,103060301,19305805,84317517,86283597,27661645,52827469,61085005,52859213,90452557,107254349,52835405,27694157,57028685,57053261,57057357,23466893,52827021,54924173,88478605,105255821,56759181,90444685,23474829,88486541,90452621,105288333,56761101,40276749,105288461,107254541,57021197,57053453,101844917,7481013,41027253,41034933,56898645,57025621,55707541,64230677,35861733,35861925,170075557,170078629,86258629,35861957,50542021,52573637,36123077,50803141,52834757,90452677,107254469,56767685,88315077,57028805,57053381,57057477,137208645,170077509,36123973,50804037,52835653,57029701,6763397,21443461,88290181,23475077,88486789,90452869,57021317,56767877,57028997,6792965,57029893,27407593,52573417,60830953,61354217,90452681,107254473,41076937,23490761,57028809,23515337,57069769,40292553,52875465,54972617,56807625,56938697,57037001,57053385,23519433,88531145,90497225,57057481,57065673,57069641,56761225,57021321,57069705,57069761,50760030,104077406,52856926,61116510,52863134,36114670,169957486,170072174,137187438,170217582,170676334,36114862,170070446,170201518,36122798,170078382,170209454,170072366,137195566,50680270,36114894,50794958,52826574,52744398,52859086,168122702,36116814,50796878,170072398,170203470,52828494,52857166,52859214,170219598,102833270,107229366,167980342,170077238,60037462,64231510,64231702,35861926,170075558,36123046,170078630,170209702,170077478,36123942,56938694,57053382,36117830,155545990,57028998,112235098,44831466,61084394,61346538,52566954,52827050,170072490,27669162,160116906,35986378,50666442,52698058,36116938,50797002,52828618,104122570,36117386,50797450,52829066,170077602,57023362,36451452,57026652,35861740,36122860,170077292,1012844,2585708,2978924,36123756,36131948,137192556,170088556,137195628,50811340,90452684,6673100,107254476,6779084,21459148,23490764,57028812,6803660,36163788,21483724,50843852,23515340,57069772,40292556,52875468,54972620,56807628,56938700,57037004,57053388,6807756,21487820,88334540,23519436,88531148,90497228,57057484,57065676,170232652,36117836,50843980,57069644,21451660,57021324,6804108,57069708,57023244,1041524,57069764,25900264,61355240,57069768,57023368,57028813,57053389,57020621,57057485,57024717,57049293,57017229,57020813,57028749,57053325,57057421,40145613,107254477,56890061,107221709,57021325,40244109,56890253,107221901,40276621,107254413,57021069]
theorem iso144 : Span.HOK 12 Fast.src144 dd144 [] := by decide +kernel
theorem smallD144 : Tall.Small dd144 := by
  have a : dd144.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY144 : Tall.Small yy144 := by
  have a : yy144.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan144 : Tall.Proof := (.done [1,1,1,1,1,2,2,2,2,2,1,1,2,2,2,1,1,1,4,4,4,1,1,1,1,4,2,1,8,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,16,4,1,1,2,4,1,1,3,1,1,1,1,2,2,2,2,1,16,1,8,4,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,16,2,8,8,8,8,8,2,2,1,8,4,2,1,2,1,1,1,1,1,1,8,1,1,1,1,1,8,2,2,2,2,2,8,1,8,1,4,1,8,8,4,4,4,4,1,4,4,4,1,1,1,1,8,1,1,1,1,1,16,4,8,4,4,1,1,1,8,1,1,1,1,8,1,16,1,4,4,4,1,1,16,16,1,1,1,3,2,2,8,1,16,1,1,1,1,1,1,2,2,8,1,1,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,1,4,4,2,2,8,4,4,2,4,4,4,4,2,1,2,1,1,2,2,2,2,2,2,2,1,4,2,16,2,2,4,2,2,2,8,2,4,1,4,8,4,4,4,4,4,4,4,4,4,4,4,4,1,2,2,1,1,1,1,1,2,2,2,1,3,2,2,2,1,2,1,1,4,16,1,16,16,16,4,2,2,8,2,2,8,1,1,1,2,4,1,4,4,1,1])
theorem col144 : Tall.check dd144 (yy144.take 332) 5 plan144 := by decide +kernel
theorem blockx144w2 : Blocked dd144 yy144 5 332 := terminal smallY144 (by decide +kernel) (Tall.checkSound smallD144 _ col144)
def pool144 : ℕ := 0x6cc251a664928d133494699904e346c8271a266138d1b309c699904b346c8259a66492cd13249668d9a82346cd211a366308d1b308c68d980e346cd019a36620cd1b350668d9843346cd219a36630cd1b30dc40d9b432075069d018b34e81b36862003f91d06cc3618366d08c033e9460d984e3028ea718366d04c183e8a6089c753144b1698366c0cc1b3506615938330a8dc198166e0cc2a1f066051f83300cfc19836690cc1b328660d9343306c5a198346d0cc1936866099b43306cda198166d0cc183e866051f433044fa198067d0cc1b318660599c33028ee19806770cc332496601974b30ac8659830751cc416b836288d61b105ac8d8227546c1139a3600b5d1b004ee8d800f746c5119636089cc3b044669d8366285c1161a3e0d986e094465b443261b8a1838dc5089c6e28c69919432619ca1838ce5089c672864837943051bca1128de5262cc2a834c6554a2319aa19309d50c886ea875025d43a412ea15609751ac249686cc630c94571861138ea30d9a43186c9a18c227352651196932894c699446634c22731a651192d3088cd6987a8322c3d418561ca0cab288cb0d94065a6c66430b63108e3b2895613864d229c326894e1930ca728946539446329c307194e1138ca72815653864d219c324d0ce19308e70c1c473844e239c30551ce416b817288c64b944a615ca2330ae1139857289446b9446235c22711ae5162837289541b905aa0dca23186e510ac37089c43b864d413c3a4905e193442f18d0617860d12bc366d0c11b368448d984e246c43712366d0491b360648d9a8324ac9c192546e0c90b370648d9a43246cca192364d0c91b168648d1b432464da192266d0c91b36864859b43246cc619216670c9139646499924b24ac865923a830e91d01a748c88d3a434469d23663505033d3828d98c6146c46b0a36613852b219c29518ce142cc670a54333850a399c2819cce146cc688a32635451839aa2889cd5154465a8a82da3451b350628d9a43146cc618a54394c51b11a6299924b14ac8658a32631c518398e2889cc7146446b8a30335c51119ae29490cf15446634aa2325a51119ad2888cd3947a82a2a35207951b3122a8d90d1544e4496a27206b5039135a98481ed46cd221a366130d3324986991a4c344cd261a3621b0d32349469590ca34a8c651a166328d2b209c68d884e34c8c271a546138d1a309c68c984e342cc271a366a04d1b348268d98c13434d289a326344d33249269590c93464d229a3a4154d1930aa686985534a492a9a506954d0934aa698924d34cc9419a564a0cd1b250668d8a8334c8d419a546a0cd1a350668c9a83344cd419a166a0cd3324866959243346c9219a36290cd3234866951a433468d219a32690cd1334866859a4334cc8619a56430cd1b218668d88c334c8c619a54630cd1a318668c98c3344cc619a16630cd1911a6699920b34ac8459a464a2cd2b2096699824b34c89259a62492cd23249669580cb34a88659a52432cd23219669590cb342c8659a32611cd1910ae698904f34a48279a32413cd1111a76a515c60c2cc6706147338303399c1a50cae0c0f9a48607cc2c30366961a62cc28cac06566434c2cb4c518558598c61d28a630e94331870a398c3819cc61c34d288e98319470d30aa3849a551c1463a8e56490c72a34863859a431d886614e82331a741192d3808cd69c14629ce56430970d3422b9682515ca4928ae1a494570d348278698453d249229e922914f09348a7a48a253d244329e1a610cf2924867941a433c24d219e12611cf
def bias144 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffcffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped144 : pool144 = values yy144 := by decide +kernel
theorem total144 : bias144 = high yy144 := by decide +kernel
theorem count144 : 354=yy144.length := by decide +kernel
def chartx144w1 : Bins := [labels 8 0x146010600fe00eb00e200db00d100cf,labels 5 0x148011f011d011a0118]
theorem inspectx144w1 : compactInspect dd144 pool144 bias144 354 57016461 343 2 332 5 chartx144w1 := by decide +kernel
theorem blockx144w1 : Blocked dd144 yy144 5 343 := singleStep smallD144 smallY144 shaped144 total144 count144 inspectx144w1 blockx144w2
def chartx144w0 : Bins := [labels 11 0x117011100f700f300ee00ed002a0026001c00190006,labels 5 0x14600ef00eb00c9000e,labels 1 0x11d]
theorem inspectx144w0 : compactInspect dd144 pool144 bias144 354 40112781 354 2 343 5 chartx144w0 := by decide +kernel
theorem blockx144w0 : Blocked dd144 yy144 5 354 := singleStep smallD144 smallY144 shaped144 total144 count144 inspectx144w0 blockx144w1
theorem thin144 : Thin dd144 yy144 5 := finalRows smallY144 blockx144w0
def omit144 : Bucket := []
def perm144 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,343,344,59,60,61,62,345,63,346,64,65,66,67,68,332,69,70,71,72,73,74,75,76,77,78,333,79,80,81,82,83,84,85,86,87,334,88,335,89,90,91,92,93,94,95,96,97,336,337,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,347,348,114,115,116,117,118,349,119,350,338,339,120,121,122,351,123,352,353,340,341,342,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331]
theorem choice144 : Span.exactList Quick.yy144 omit144 yy144 perm144 := by decide +kernel
theorem limit144 : Span.Limit 12 5 Fast.src144 := by
  apply Span.submit iso144 Quick.cover144 smallY144 choice144 thin144
  simp [omit144]
#print axioms limit144
def dd145 : Bucket := Quick.dd145
def yy145 : Bucket := Quick.yy145
theorem iso145 : Span.HOK 12 Fast.src145 dd145 [] := by decide +kernel
theorem smallD145 : Tall.Small dd145 := by
  have a : dd145.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY145 : Tall.Small yy145 := by
  have a : yy145.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan145 : Tall.Proof := (.done [4,4,1,4,4,8,8,4,4,1,2,6,2,8,2,2,2,2,8,8,8,2,2,2,2,2,8,2,1,1,1,2,2,2,1,1,8,1,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,8,8,2,2,1,2,1,1,2,2,1,1,2,8,1,1,2,2,4,2,4,2,1,2,2,8,1,3,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,2,4,2,2,4,1,4,4,4,4,8,4,4,4,1,4,1,1,4,4,4,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,4,8,8,8,2,4,4,1,1,1,1,1,1,1,1,1,1,8,2,8,4,5,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,8,1,1,4,2,2,2,2,1,1,1,1,2,8,1,1,1])
theorem col145 : Tall.check dd145 (yy145.take 202) 5 plan145 := by decide +kernel
theorem blockx145w0 : Blocked dd145 yy145 5 202 := terminal smallY145 (by decide +kernel) (Tall.checkSound smallD145 _ col145)
theorem thin145 : Thin dd145 yy145 5 := finalRows smallY145 blockx145w0
theorem limit145 : Span.Limit 12 5 Fast.src145 := Span.submitDirect iso145 Quick.cover145 thin145
#print axioms limit145
def dd146 : Bucket := Quick.dd146
def yy146 : Bucket := Quick.yy146
theorem iso146 : Span.HOK 12 Fast.src146 dd146 [] := by decide +kernel
theorem smallD146 : Tall.Small dd146 := by
  have a : dd146.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY146 : Tall.Small yy146 := by
  have a : yy146.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan146 : Tall.Proof := (.done [1,1,16,4,16,8,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,8,8,2,2,16,4,2,2,2,2,2,4,1,4,4,1,1,4,8,4,8,1,8,1,16,1,8,4,8,1,2,2,2,4,2,16,4,4,4,16,8,4,4,8,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,4,1,2,2,1,1,2,1,1,2,2,1,8,1,2,2,1,1,1,8,2,2,1,2,2,4,4,4,4,1,4,1,1,8,4,4,4,1,1,1,1,4,8,2,2,8,4,4])
theorem col146 : Tall.check dd146 (yy146.take 136) 5 plan146 := by decide +kernel
theorem blockx146w0 : Blocked dd146 yy146 5 136 := terminal smallY146 (by decide +kernel) (Tall.checkSound smallD146 _ col146)
theorem thin146 : Thin dd146 yy146 5 := finalRows smallY146 blockx146w0
theorem limit146 : Span.Limit 12 5 Fast.src146 := Span.submitDirect iso146 Quick.cover146 thin146
#print axioms limit146
def dd147 : Bucket := Quick.dd147
def yy147 : Bucket := Quick.yy147
theorem iso147 : Span.HOK 12 Fast.src147 dd147 [] := by decide +kernel
theorem smallD147 : Tall.Small dd147 := by
  have a : dd147.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY147 : Tall.Small yy147 := by
  have a : yy147.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan147 : Tall.Proof := (.done [1,1,2,2,2,1,1,2,1,2,2,1,2,1,1,4,4,8,1,8,1,2,1,1,1,1,1,1,1,4,1,3,1,1,8,1,1,1,1,1,1,1,1,1,8,8,8,4,8,1,1,2,4,1,1,1,2,2,2,2,4,1,1,1,1,1,1,1,1,2,2,2,2,4,1,4,1,2,4,2,1,2,2,1,2,4,2,1,2,1,1,1,1,2,2,1,8,2,2,8,2,8,1,1,2,4,4,4,4,1,1,1,4,4,4,1,1,8,8,8,8,8,4,2,2,2,2,4,2,2])
theorem col147 : Tall.check dd147 (yy147.take 130) 5 plan147 := by decide +kernel
theorem blockx147w0 : Blocked dd147 yy147 5 130 := terminal smallY147 (by decide +kernel) (Tall.checkSound smallD147 _ col147)
theorem thin147 : Thin dd147 yy147 5 := finalRows smallY147 blockx147w0
theorem limit147 : Span.Limit 12 5 Fast.src147 := Span.submitDirect iso147 Quick.cover147 thin147
#print axioms limit147
def dd148 : Bucket := Quick.dd148
def yy148 : Bucket := Quick.yy148
theorem iso148 : Span.HOK 12 Fast.src148 dd148 [] := by decide +kernel
theorem smallD148 : Tall.Small dd148 := by
  have a : dd148.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY148 : Tall.Small yy148 := by
  have a : yy148.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan148 : Tall.Proof := (.done [8,8,1,1,1,1,1,1,1,1,1,1,1,4,2,2,1,2,8,8,8,2,16,1,1,1,1,1,1,1,2,4,1,1,4,2,4,2,2,8,1,1,1,4,2,2,2,1,1,2,16,4,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,4,1,1,2,1,2,1,2,2,8,8,8,1,2,2,2,8,8,2,2,16,2,2,2,1])
theorem col148 : Tall.check dd148 (yy148.take 95) 5 plan148 := by decide +kernel
theorem blockx148w0 : Blocked dd148 yy148 5 95 := terminal smallY148 (by decide +kernel) (Tall.checkSound smallD148 _ col148)
theorem thin148 : Thin dd148 yy148 5 := finalRows smallY148 blockx148w0
theorem limit148 : Span.Limit 12 5 Fast.src148 := Span.submitDirect iso148 Quick.cover148 thin148
#print axioms limit148
def dd149 : Bucket := Quick.dd149
def yy149 : Bucket := Quick.yy149
theorem iso149 : Span.HOK 12 Fast.src149 dd149 [] := by decide +kernel
theorem smallD149 : Tall.Small dd149 := by
  have a : dd149.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY149 : Tall.Small yy149 := by
  have a : yy149.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan149 : Tall.Proof := (.done [4,16,16,16,8,16,8,4,1,4,4,1,8,8,2,4,8,8,4,8,8,8,4,4,8,8,8,8,8,8,8,8,8,4,4,1,8,16,2,4,2,16,2,2,3,1,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,16,16,16,16,2,1,4,1,1,1,2,4,8,8,4,2,16,2,2,2,2,2,2,10,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2])
theorem col149 : Tall.check dd149 (yy149.take 105) 5 plan149 := by decide +kernel
theorem blockx149w0 : Blocked dd149 yy149 5 105 := terminal smallY149 (by decide +kernel) (Tall.checkSound smallD149 _ col149)
theorem thin149 : Thin dd149 yy149 5 := finalRows smallY149 blockx149w0
theorem limit149 : Span.Limit 12 5 Fast.src149 := Span.submitDirect iso149 Quick.cover149 thin149
#print axioms limit149
def dd150 : Bucket := Quick.dd150
def yy150 : Bucket := Quick.yy150
theorem iso150 : Span.HOK 12 Fast.src150 dd150 [] := by decide +kernel
theorem smallD150 : Tall.Small dd150 := by
  have a : dd150.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY150 : Tall.Small yy150 := by
  have a : yy150.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan150 : Tall.Proof := (.done [2,2,16,2,2,8,1,1,8,1,3,2,1,1,2,8,2,16,1,8,8,8,2,8,2,8,1,1,1,1,1,8,1,1,8,2,2,2,2,2,2,1,1,4,1,2,8,16,2,1,1,1,8,1,2,2,1,1,1,1,1,1,16,4,4,2,2,8,2,2,1,1,1,1,16,8,8,8,8,8,16,8,8,1,2,2,2,2,16,8,4,8,4,16,4,8,1,4,2,4,2,2,1,4,4,8,4])
theorem col150 : Tall.check dd150 (yy150.take 107) 5 plan150 := by decide +kernel
theorem blockx150w0 : Blocked dd150 yy150 5 107 := terminal smallY150 (by decide +kernel) (Tall.checkSound smallD150 _ col150)
theorem thin150 : Thin dd150 yy150 5 := finalRows smallY150 blockx150w0
theorem limit150 : Span.Limit 12 5 Fast.src150 := Span.submitDirect iso150 Quick.cover150 thin150
#print axioms limit150
def dd151 : Bucket := Quick.dd151
def yy151 : Bucket := Quick.yy151
theorem iso151 : Span.HOK 12 Fast.src151 dd151 [] := by decide +kernel
theorem smallD151 : Tall.Small dd151 := by
  have a : dd151.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY151 : Tall.Small yy151 := by
  have a : yy151.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan151 : Tall.Proof := (.done [1,1,2,2,2,2,1,8,8,1,1,1,4,4,1,2,2,4,1,1,1,4,1,1,1,2,2,2,8,4,2,4,2,8,2,1,1,4,2,2,2,2,2,2,8,1,8,4,1,2,2,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,1,1,4,1,1,2,2,2,2,2,2,2,2,2,2,2,2,1,4,1,1,1,4,8,8,1,1,2,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,8,2,2,2,2,2,2,4,4,2,4,2,4,4,4,4,2,2,2,4,4,2,2,8,8,8,1,8,8,1,3,8,1,1,8,2,8,1,2,1,8,8,8,8,8,8,8,4,4,4,1,8,2,1,1,2,8,4,1,4,4,4,8,8,8,2,8,1,2,2,4,1,2,2,2,8,8,8,1,8,1,2,2,2])
theorem col151 : Tall.check dd151 (yy151.take 199) 5 plan151 := by decide +kernel
theorem blockx151w0 : Blocked dd151 yy151 5 199 := terminal smallY151 (by decide +kernel) (Tall.checkSound smallD151 _ col151)
theorem thin151 : Thin dd151 yy151 5 := finalRows smallY151 blockx151w0
theorem limit151 : Span.Limit 12 5 Fast.src151 := Span.submitDirect iso151 Quick.cover151 thin151
#print axioms limit151
def dd152 : Bucket := Quick.dd152
def yy152 : Bucket := Quick.yy152
theorem iso152 : Span.HOK 12 Fast.src152 dd152 [] := by decide +kernel
theorem smallD152 : Tall.Small dd152 := by
  have a : dd152.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY152 : Tall.Small yy152 := by
  have a : yy152.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan152 : Tall.Proof := (.done [2,2,4,8,8,4,4,8,1,8,2,2,2,2,2,2,2,1,1,1,1,1,1,1,8,1,4,4,1,1,8,1,1,2,2,4,4,4,4,8,4,2,8,8,4,4,4,4,2,2,4,2,2,2,2,4,2,2,2,2,2,2,2,2,2,4,8,8,8,8,8,4,4,4,8,4,4,4,2,4,1,4,2,4,1,2,1,4,1,4,4,4,1,4])
theorem col152 : Tall.check dd152 (yy152.take 94) 5 plan152 := by decide +kernel
theorem blockx152w0 : Blocked dd152 yy152 5 94 := terminal smallY152 (by decide +kernel) (Tall.checkSound smallD152 _ col152)
theorem thin152 : Thin dd152 yy152 5 := finalRows smallY152 blockx152w0
theorem limit152 : Span.Limit 12 5 Fast.src152 := Span.submitDirect iso152 Quick.cover152 thin152
#print axioms limit152
end Ribbon
