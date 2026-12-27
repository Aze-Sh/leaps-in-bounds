import Simples
import FamilyLists
import ScreenGroup23
import ScreenGroup24
import ScreenGroup25
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd189 : Bucket := Quick.dd189
def yy189 : Bucket := Quick.yy189
theorem iso189 : Span.HOK 12 Fast.src189 dd189 [] := by decide +kernel
theorem smallD189 : Tall.Small dd189 := by
  have a : dd189.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY189 : Tall.Small yy189 := by
  have a : yy189.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan189 : Tall.Proof := (.done [8,8,8,2,8,16,2,2,8,16,1,8,8,8,1,1,1,1,16,8,16,1,4,4,4,4,1,1,1,8,1,16,1,1,16,2,1,1,1,8,1,1,4,2,2,2,3,2,2,2,2,1,2,2,16,1,1,1,1,1,2,8,3,1,8,1,1,1,1,1,2,2,1,1,8,2,8,8,2,2,2,2,8,2,8,8,8,2,2,2,4,2,2,2,4,2,2,2,2,2,2,2,3,2,2,2,2,1,2,2,1,2,1,1,8,8,8,1,16,1,8,8,2,8,8,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,2,1,2,2,4,1,2,1,2,4,6,2,2,4,2,3,2,2,2,4,2,2,2,1,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,1,1,1,16,1,1,1,2,1,16,1,2,2,2,2,2,2,2,4,4,2,1,1,4,4,4,8,1,16,2,2,4,2,1,1,2,8,1,1,1,1,1,1,2,8,8,8,8,1,1,8,1,2,2,2,2,1,16,1,8,8,8,2,2,2,8,1,1,8,8,2,1,2,1,4,8,8,2])
theorem col189 : Tall.check dd189 (yy189.take 258) 5 plan189 := by decide +kernel
theorem blockx189w0 : Blocked dd189 yy189 5 258 := terminal smallY189 (by decide +kernel) (Tall.checkSound smallD189 _ col189)
theorem thin189 : Thin dd189 yy189 5 := finalRows smallY189 blockx189w0
theorem limit189 : Span.Limit 12 5 Fast.src189 := Span.submitDirect iso189 Quick.cover189 thin189
#print axioms limit189
def dd190 : Bucket := Quick.dd190
def yy190 : Bucket := [105431163,206637467,102374451,72013875,155330973,35277213,51005853,51530141,152193437,168970653,169363869,21148013,17486189,4911213,139667853,152250765,155396493,35342733,51071373,51595661,10184845,13330573,13854861,206317781,96741589,206342357,206348501,84726101,139237973,139229269,72144981,206329941,206346325,206334037,96782421,80373909,206334101,155627797,84595045,13293669,80402533,72013925,76208229,79878245,80271461,80369765,80386149,80398437,5173349,80400485,96784485,80402469,80402501,102451589,14116997,90218873,107512185,88262841,53133625,53021593,23275929,153299353,155396505,35342745,51071385,84625817,101403033,51595673,102320537,53152153,154339737,205064601,107547033,102449561,102451353,53168409,23245161,84595049,19632489,53186921,36409705,51089769,52662633,53055849,53121385,107516265,53154153,53182825,53186665,53186857,53186889,154347913,102451593,107516273,92850801,53122353,3857457,12241969,84479953,84773585,103292753,86576977,94900049,94965073,206346833,86577041,53186913,80402529,12246049,12278817,12295201,138836118,72013974,206330006,206711014,206735590,206741734,206739634,3906706,85166818,7576738,21410028,155627756,138850540,151433452,155365612,155496684,155594988,155619564,155623660,23245164,5173356,155627628,153923692,155627692,155627724,154347916,14117004,206346452,155627748,80402532,19599256,53088152,53152664,102451608,155627752,53186920,51844040,51876552,51876680,2072256,206768531,206739731,102386069,102451609,68897177,85150105,101927321,102386073,102435225,206768537,102451481,102451601]
theorem iso190 : Span.HOK 12 Fast.src190 dd190 [] := by decide +kernel
theorem smallD190 : Tall.Small dd190 := by
  have a : dd190.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY190 : Tall.Small yy190 := by
  have a : yy190.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan190 : Tall.Proof := (.done [4,1,4,4,1,1,1,1,1,16,1,4,2,2,16,16,8,1,1,16,16,16,16,2,2,2,2,4,4,2,4,4,4,2,2,16,2,2,4,2,6,2,2,2,2,2,2,2,2,2,4,2,2,1,2,8,4,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,4,1,4,5,1,1,1,1,4,4,4,1,4,1,1,1,1,4,4,4,4,4,1,1,1,1,1,1,4,1,4,2,4,4,4,2,2,2,2,2,2,4,1,8,8,2,10,2,2,2,2,2,2,2,8,2,2,4,2,2,8,2,2,2,2,1,1,1,1,2,8,1,8,8,2])
theorem col190 : Tall.check dd190 (yy190.take 151) 5 plan190 := by decide +kernel
theorem blockx190w1 : Blocked dd190 yy190 5 151 := terminal smallY190 (by decide +kernel) (Tall.checkSound smallD190 _ col190)
def pool190 : ℕ := 0x186d2644c369232c53099930d84cc98692664c269332513499920da4cc986d2664c34932ac52991362984c9807e7b0062f269031792c818b89e40cae45a128d61d061b499819585cc0ca83e602561f304cad8644a35872313263501aed118933298c4a35866251ac2b125960d8946b06c0277836058ac5b128d41d894690ec4a318762512c3b128561d8906b0ec4235876251ac3b028d61d80739ca2289c57100ee72498a53164c52a0e662944733148a399898b12c44ad8964233c4b02ee7084176b8420badc212656c308cae4584a521f22c4c9a512d486a896a03d44a521ea26281f51286c56894243f44175986203adc311954a98962329c4cd122e261b498949994c48cae4524657225232b9069195c0b48cac45a4cd122d232a9169194c8b48c8e45a461722d222b9169195c8b484ae45a4a15a2d2162b169195a48c986d2264c368332669099961c84cca4cc266465613326194999189a4cc982d2664a16933230b499910da4cca50ca6652465332163299919485cc8cab04e4a85917266881792b050bc835da214c36930a4cad8452656c1297134194995a0ca04ef0652656432932a6194994b0ca4c8d8652616c32922b6194895b0ca4cad8650656c32942b459528d622ac4c6895265344a97132155898d0aac4c98556262c2a91336155098f0aa84c9a5528668aab132835589911aa5c428d5626146a834da234196d11a09b688d189a4c68c2d2634436931a943298d48994c6a14ca634095e0da10ad16d0a158b6a8612675424933a912499d18924ce8c292674434933a942299d2256c19986870cd8a21336648c07b
def bias190 : ℕ := 0x3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped190 : pool190 = values yy190 := by decide +kernel
theorem total190 : bias190 = high yy190 := by decide +kernel
theorem count190 : 163=yy190.length := by decide +kernel
def chartx190w0 : Bins := [labels 31 0x8c00850083006a00680063005f005e005d0059005800550053005200510050004f004e0038003700320030002c00270020001f001e001d001c001b0000,labels 28 0x950094009300920091008700860084008200810080007f007d007c007b007a00790078005a005700560054004f004c003a000d000c000b,labels 16 0x96008b008a0089007e007a00710025002400220021001a0019001800170015]
theorem inspectx190w0 : compactInspect dd190 pool190 bias190 163 68290833 163 2 151 5 chartx190w0 := by decide +kernel
theorem blockx190w0 : Blocked dd190 yy190 5 163 := singleStep smallD190 smallY190 shaped190 total190 count190 inspectx190w0 blockx190w1
theorem thin190 : Thin dd190 yy190 5 := finalRows smallY190 blockx190w0
def omit190 : Bucket := []
def perm190 : Bucket := [0,1,2,3,151,152,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,153,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,154,155,64,65,66,67,156,157,68,158,159,69,70,160,71,72,73,74,161,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,162,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150]
theorem choice190 : Span.exactList Quick.yy190 omit190 yy190 perm190 := by decide +kernel
theorem limit190 : Span.Limit 12 5 Fast.src190 := by
  apply Span.submit iso190 Quick.cover190 smallY190 choice190 thin190
  simp [omit190]
#print axioms limit190
def dd191 : Bucket := Quick.dd191
def yy191 : Bucket := Quick.yy191
theorem iso191 : Span.HOK 12 Fast.src191 dd191 [] := by decide +kernel
theorem smallD191 : Tall.Small dd191 := by
  have a : dd191.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY191 : Tall.Small yy191 := by
  have a : yy191.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan191 : Tall.Proof := (.done [2,2,1,3,1,2,2,8,2,2,2,2,1,2,1,4,2,2,2,8,8,8,8,2,2,8,8,2,8,1,1,1,2,6,4,2,2,2,2,2,2,2,2,2,2,2,2,2,8,1,2,1,1,1,4,2,1,1,1,1,1,1,4,1,1,1,1,1,1,2,1,2,1,2,4,8,1,1,1,1,1,1,1,1,1,2,1,1,2,2,2,2,2,4,2,2,8,8,8,8,2,8,8,8,2,2,8,2,8,8,2,2,2,2,4,4,4])
theorem col191 : Tall.check dd191 (yy191.take 117) 5 plan191 := by decide +kernel
theorem blockx191w0 : Blocked dd191 yy191 5 117 := terminal smallY191 (by decide +kernel) (Tall.checkSound smallD191 _ col191)
theorem thin191 : Thin dd191 yy191 5 := finalRows smallY191 blockx191w0
theorem limit191 : Span.Limit 12 5 Fast.src191 := Span.submitDirect iso191 Quick.cover191 thin191
#print axioms limit191
def dd192 : Bucket := Quick.dd192
def yy192 : Bucket := Quick.yy192
theorem iso192 : Span.HOK 12 Fast.src192 dd192 [] := by decide +kernel
theorem smallD192 : Tall.Small dd192 := by
  have a : dd192.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY192 : Tall.Small yy192 := by
  have a : yy192.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan192 : Tall.Proof := (.done [4,4,4,2,2,4,4,4,4,4,1,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,16,2,2,16,2,16,4,2,2,2,2,4,4,8,2,2,4,2,2,2,2,2,2,8,8,8,16,8,8,8,8,2,2,1,2,2,1,1,3,1,2,1,1,1,16,16,16,2,2,8,2,1,16,1,1,1,1,1,16,2,2,2,2,18,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,1,2,4,4,1,2,1,1,2,2,1,16,16,16,8,1,1,1,1,1,1,1,8,1,1,1,1,1,2,16,8,1,8,8,4,1,4,16,1,4,1,1,1,2,1,1,1,2,1,1,16,1,8,2,2,2,8,2,2,8,8,1,2,2,1,1,1,16,16,16,1,2,2,1,1,1,1,1,8,8,1,1,1,1,1,8])
theorem col192 : Tall.check dd192 (yy192.take 198) 5 plan192 := by decide +kernel
theorem blockx192w0 : Blocked dd192 yy192 5 198 := terminal smallY192 (by decide +kernel) (Tall.checkSound smallD192 _ col192)
theorem thin192 : Thin dd192 yy192 5 := finalRows smallY192 blockx192w0
theorem limit192 : Span.Limit 12 5 Fast.src192 := Span.submitDirect iso192 Quick.cover192 thin192
#print axioms limit192
def dd193 : Bucket := Quick.dd193
def yy193 : Bucket := [42542367,176760095,143205663,168371487,176235807,176694559,143328543,176751903,176817439,176759071,176759839,210437151,176760079,34415959,168633431,176557335,42804503,177022231,143467799,168633623,176497943,176760087,176956695,177014039,177021207,177021975,210469911,42804551,59057479,59516231,177022023,29649287,177022215,168375387,168962843,176302875,177220379,143336731,176760091,176825627,51929931,210444875,176565011,177022227,50660797,59049149,159712445,176489661,34366781,34415933,50668861,151332157,168109373,168371517,51127613,151790909,168568125,168183101,168445245,168576317,151455037,51142973,168632637,43070525,177288253,143733821,168899645,176239677,177222717,177280061,10298429,42804285,143991869,152380477,59057213,159720509,176497725,43590717,176759869,177284157,59515965,160179261,176956477,51490877,177287229,177020989,59049373,161580189,42804509,177022237,143467805,168633629,59057437,159720733,176497949,176760093,59516189,160179485,176956701,177014045,177021213,177288221,177021981,210469917,50668973,59057325,159720621,176497837,168633645,177288237,177021997,59057549,177022221,18187509,84247797,85230837,152405109,85754997,50662837,18189493,152407221,135630005,151358645,152145077,152341685,143985845,152374453,59051189,159714485,176491701,177278133,152405173,152406197,152407093,177288245,51492917,177023029,85772341,20284629,2991445,19244373,19703125,53224789,53256533,20292693,59051413,144018581,152407189,159747221,151489813,153455893,153521429,177022229,15834133,157715477,15840277,15841301,65058837,152407205,20292805,157715717,152372857,50662841,46209721,42798265,177015993,143461561,168627385,59051193,159714489,176491705,176753849,59509945,160173241,176950457,177013945,177014969,135548729,1468217,135669561,151398201,152315705,135677753,50750265,152374585,35284281,135734585,151463225,168633657,152380729,152381753,143986233,135734841,143074873,151463481,143992377,152380985,159721017,143993401,176499257,177285689,43588665,177015865,43594809,176763961,177288249,177022009,35239993,51492921,51951673,43595833,177023033,20260441,152381017,153429593,59051417,113318553,177015961,135679769,176565017,177022233,15837721,43628569,176761513,177015977,177022121,177023145,177023529,1936625,18189553,18648305,85755121,101550321,85756145,152407153,13704881,113318577,152407217,177015985,3582801,20286801,20292945,20293969,142804670,34170174,168371518,168379710,168907326,177283646,176759870,209913502,176760094,210437406,159458990,43606574,161556110,100996470,101516662,201660022,209913526,168113462,34432310,168633654,101532982,168641846,202196278,101019958,101540150,177022006,177022230,101533030,53240646,143337130,101520754,168637746,101544242,161547964,34432316,168633660,168641852,143988284,3499580,20260412,143992380,152380988,153429564,159721020,161556028,135743036,20275772,157696572,143995964,176501820,177288252,177022012,177022236,161556140,10315308,20284660,153457268,152407220,15801908,140856884,3529268,6674996,7461428,20297780,84396436,139677332,177015992,177026104,168633661,135079229,168625469,177022013,143467581,168633405,177013821,202212469,168633653,177015861,177022005]
theorem iso193 : Span.HOK 12 Fast.src193 dd193 [] := by decide +kernel
theorem smallD193 : Tall.Small dd193 := by
  have a : dd193.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY193 : Tall.Small yy193 := by
  have a : yy193.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan193 : Tall.Proof := (.done [1,3,1,1,2,1,8,2,8,1,8,2,16,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,8,1,8,1,1,8,16,2,2,1,1,1,1,2,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,8,1,16,1,1,8,24,8,8,8,8,8,1,1,2,4,1,2,2,1,8,8,1,1,1,16,8,1,2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,16,1,2,1,1,2,2,1,8,1,1,1,4,4,4,4,1,4,4,20,4,4,4,4,2,4,4,2,2,2,4,4,4,8,4,1,1,4,1,1,1,1,1,1,4,2,4,2,2,4,4,1,4,4,4,4,16,4,4,4,4,1,16,2,6,2,2,2,2,2,2,1,2,2,2,2,1,1,1,1,1,1,1,4,1,8,8,1,16,4,2,1,1,1,1,1,1,1,1,2,2,2,8,8,8,1,2,1,1,2,1,1,1,1,1,2,2,1,1,1,2,2,2,2,1,1,1,4,4,1,1,2,1,4,2,2,4,2,1,4,1,1,8,8,8,8,8,8,8,8,2,8,8,8,16,8,8,8,8,8,1,1,8,8,8,8,1,2,2,8,1,8,8,1,1,4,1,1,8,8,16,1,16,1,16,16,16,4,4,16,8,2,8,2,2,4,8,4,4,4,4,4,4,4,4,4,2,4,2,8])
theorem col193 : Tall.check dd193 (yy193.take 311) 5 plan193 := by decide +kernel
theorem blockx193w1 : Blocked dd193 yy193 5 311 := terminal smallY193 (by decide +kernel) (Tall.checkSound smallD193 _ col193)
def pool193 : ℕ := 0x151a486aa8d0c35506929ab03611d551a087aa0d243d446921eaa3490f541a0a7a80d253d506929eaa34d0e151a19708534e94283e4ca04d6e0d00e3b468065da3401aed1a219538d01e23c689158cb4492c93a04d613d013acc589a126ac546928e2a3490f15226878a85343c44a9a1e259908f026ac478817463c4d0931e261498f124a4c78915263c44a931e04d498f006acc78895163c506a29e283494f041aca789a106bc306b8992834d4c8c1a2ae488b26aa19631a31835159951a4a2ca8d2436306b09b1815c4d981a8a6ca0d4536306a29b283494d841aca6ca053536641835b301459d8c1a0aec60515764d093470a6588b93024d5cc8b051e544928f320c1a79512487ca91223e508a91f282514f94124a7c209653e441835f04d6a54426b4aa21358d5101b55a8aa3432c522b19626c11ab10688f58a45631c4a3911e260d88f128e4278847233c422b19e201d8cf15469514aa34a2a551a4952a8d0ca954495548a66e0641e35432a8d2519543158ca0593c6551a19326c11a991c286cca494996522a4cb21352659546941c8a64e0e46317072311b83910cdc1caa3490e55226872a89343914c9a1caa3430e45323872a912a39542951ca254a8e530a4c72915263944a931ca41c98e510e4c72817263944a871ca454a4e522a4a72a0d2539483929ca05c94e4434ca729150d39183319ca0591ce52284e72906273940b139c80599ce50289e72a8d08b9546825caa3032e5318197238c0cb9544865caa1432e530a19723850cb9506865ca23432e551a197228d0cb91608d5c8c1436e522a0cf29668d0509ad262a45632947c1702a0f1b815078da0aa59a30541e3382aa8d2515493468aa496345520f1a2a9858c9548ac64aa256325470a1b2a135a45519650aa8cb095542594aaa125a555016d2aa84d61354a39906aa8d2835188dc1aaa44d0d522b186a91588b548ac25aaa4432d550a196a9850cb51c2865aa45432d512a196a9148cb5488c65aa41632d502b196a9158cb508ac65a8c1436d4a3908ea915847528a427a941613d422b09eaa8d250d1c292c6aa3490b5522685aa0d252d5429256a61492b470a495a30525ad645c20eaa349075522683aa8d211d546828eaa3094753184a3a38c251d544928eaa14947530a4a3a385251d506928ea234947551a4a3a28d251d4d0c24e8e14167551a407aa91303d188d81eaa3090f5318487a38c243d548921eaa2490f4532487aa85243d4c2921e8e1490f522a487a895243d146921e827490f5522287aa90343d5409a1ea844d0f5122687aa91343d1489a1ea83484f4618c27a907053d506229ea82914f540c8a7aa0c253d486129e8c3094f54124a7aa05253d482929e8c1494f441a4a7a20c653d542825ea61412f470a097a30505bd5469289aa18ac4d9164496318634b545128daa24946d1164a36a902b1b541158da848ac6d41268b6a8d25070e234c3aa34911c7184a8e385254714692a3b22e105d51a482ea8d2117546828baa30945d5124a2ea852517506928ba234945d51a4a2e28d2517543068ba834915c41a4aaea89250f645820faa24907d512423ea8a051f544828fa22c147d5104a3ea81251f504928fa224947d5124a3e289251f
def bias193 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff
theorem shaped193 : pool193 = values yy193 := by decide +kernel
theorem total193 : bias193 = high yy193 := by decide +kernel
theorem count193 : 322=yy193.length := by decide +kernel
def chartx193w0 : Bins := [labels 11 0x134013100ff00fe00fa00dd00d80028002400230022]
theorem inspectx193w0 : compactInspect dd193 pool193 bias193 322 135070773 322 2 311 5 chartx193w0 := by decide +kernel
theorem blockx193w0 : Blocked dd193 yy193 5 322 := singleStep smallD193 smallY193 shaped193 total193 count193 inspectx193w0 blockx193w1
theorem thin193 : Thin dd193 yy193 5 := finalRows smallY193 blockx193w0
def omit193 : Bucket := []
def perm193 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,311,312,50,51,52,53,54,55,56,57,58,59,60,313,61,62,63,64,65,66,67,68,69,70,71,314,315,316,72,73,74,75,76,77,78,79,80,81,82,317,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,318,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,319,133,320,134,321,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310]
theorem choice193 : Span.exactList Quick.yy193 omit193 yy193 perm193 := by decide +kernel
theorem limit193 : Span.Limit 12 5 Fast.src193 := by
  apply Span.submit iso193 Quick.cover193 smallY193 choice193 thin193
  simp [omit193]
#print axioms limit193
def dd194 : Bucket := Quick.dd194
def yy194 : Bucket := Quick.yy194
theorem iso194 : Span.HOK 12 Fast.src194 dd194 [] := by decide +kernel
theorem smallD194 : Tall.Small dd194 := by
  have a : dd194.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY194 : Tall.Small yy194 := by
  have a : yy194.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan194 : Tall.Proof := (.done [4,8,4,1,2,2,4,8,8,4,8,4,4,4,4,1,8,1,4,4,4,8,4,2,4,1,8,8,8,8,1,4,4,8,4,1,1,4,2,4,2,1,2,2,2,2,2,2,1,4,2,2,4,2,2,2,2,2,2,2,2,4,2,2,2,2,1,2,8,2,1,1,2,2,2,2,2,2,1,1,8,4,1,2,1,1,1,2,1,1,8,1,8,2,2,1,2,8,1,4,1,1,1,2,1,2,2,2,1,1,2,2,1,2,1,2,2,2,2,2,2,2,2,2,1,2,2])
theorem col194 : Tall.check dd194 (yy194.take 127) 5 plan194 := by decide +kernel
theorem blockx194w0 : Blocked dd194 yy194 5 127 := terminal smallY194 (by decide +kernel) (Tall.checkSound smallD194 _ col194)
theorem thin194 : Thin dd194 yy194 5 := finalRows smallY194 blockx194w0
theorem limit194 : Span.Limit 12 5 Fast.src194 := Span.submitDirect iso194 Quick.cover194 thin194
#print axioms limit194
def dd195 : Bucket := Quick.dd195
def yy195 : Bucket := Quick.yy195
theorem iso195 : Span.HOK 12 Fast.src195 dd195 [] := by decide +kernel
theorem smallD195 : Tall.Small dd195 := by
  have a : dd195.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY195 : Tall.Small yy195 := by
  have a : yy195.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan195 : Tall.Proof := (.done [4,4,2,16,1,1,1,1,2,2,2,2,2,2,2,8,4,4,1,2,2,2,2,4,2,1,1,1,4,8,1,1,1,1,1,4,4,4,1,4,4,4,4,4,1,1,4,4,1,1,8,1,1,1,1,4,8,2,2,2,2,2,8,4,2,2,2,2,4])
theorem col195 : Tall.check dd195 (yy195.take 69) 5 plan195 := by decide +kernel
theorem blockx195w0 : Blocked dd195 yy195 5 69 := terminal smallY195 (by decide +kernel) (Tall.checkSound smallD195 _ col195)
theorem thin195 : Thin dd195 yy195 5 := finalRows smallY195 blockx195w0
theorem limit195 : Span.Limit 12 5 Fast.src195 := Span.submitDirect iso195 Quick.cover195 thin195
#print axioms limit195
def dd196 : Bucket := Quick.dd196
def yy196 : Bucket := Quick.yy196
theorem iso196 : Span.HOK 12 Fast.src196 dd196 [] := by decide +kernel
theorem smallD196 : Tall.Small dd196 := by
  have a : dd196.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY196 : Tall.Small yy196 := by
  have a : yy196.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan196 : Tall.Proof := (.done [4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,2,1,1,1,1,1,4,2,4,4,4,1,4,1,4,4,2,4,2,4,4,4,4,2,2,2,1,1,1,2,2,2,2,2,4,1,1,2,2,1,2,2,1,4,2,1,2,2,2,2,2,2,2,2,2,2,2,1,4,1,1,1,2,2,2,2,2])
theorem col196 : Tall.check dd196 (yy196.take 82) 5 plan196 := by decide +kernel
theorem blockx196w0 : Blocked dd196 yy196 5 82 := terminal smallY196 (by decide +kernel) (Tall.checkSound smallD196 _ col196)
theorem thin196 : Thin dd196 yy196 5 := finalRows smallY196 blockx196w0
theorem limit196 : Span.Limit 12 5 Fast.src196 := Span.submitDirect iso196 Quick.cover196 thin196
#print axioms limit196
def dd197 : Bucket := Quick.dd197
def yy197 : Bucket := Quick.yy197
theorem iso197 : Span.HOK 12 Fast.src197 dd197 [] := by decide +kernel
theorem smallD197 : Tall.Small dd197 := by
  have a : dd197.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY197 : Tall.Small yy197 := by
  have a : yy197.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan197 : Tall.Proof := (.done [1,1,1,1,1,1,1,2,2,4,2,2,2,1,1,1,1,4,4,2,4,4,2,2,4,2,1,1,4,2,2,1,1,1,1,4,2,1,1,2,1,1,2,4,2,2,2,2,1,2,2,2,2,2,4,2])
theorem col197 : Tall.check dd197 (yy197.take 56) 5 plan197 := by decide +kernel
theorem blockx197w0 : Blocked dd197 yy197 5 56 := terminal smallY197 (by decide +kernel) (Tall.checkSound smallD197 _ col197)
theorem thin197 : Thin dd197 yy197 5 := finalRows smallY197 blockx197w0
theorem limit197 : Span.Limit 12 5 Fast.src197 := Span.submitDirect iso197 Quick.cover197 thin197
#print axioms limit197
def dd198 : Bucket := Quick.dd198
def yy198 : Bucket := Quick.yy198
theorem iso198 : Span.HOK 12 Fast.src198 dd198 [] := by decide +kernel
theorem smallD198 : Tall.Small dd198 := by
  have a : dd198.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY198 : Tall.Small yy198 := by
  have a : yy198.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan198 : Tall.Proof := (.done [1,1,16,16,16,8,1,16,16,16,4,12,4,8,8,8,4,4,8,8,2,8,2,2,2,1,1,2,8,4,8,8,8,1,2,2,2,8,8,8,24,8,8,8,8,8,8,8,8,8,8,2,8,2,2,2,2,2,8,4,4,1,1,1,1,1,1,1,1,4,4,2,1,2,1,1,2,2,1,2,4,2,1,4,12,4,4,4,4,4,4,4,4,4,4,8,1,4,8,4,4,1,8,4,4,2,4,8,4,4,1,1,1,8,1,1,1,1,1,1,1,1,4,4,2,2,4,4,1,2,4,4,4,4,1,4,1,1,1,4,4,4,1,8,4,8,8,8,4,4,2,2,2,8,8,8,8,8,1,8,8,1,1,1,8,4,8,4,8,24,8,8,8,8,8,8,8,8,2,8,8,8,16,16,1,4,8,1,4,4,4,1,4,4,4,4,1,4,4,1,5,4,1,1,1,4,1,1,1,8,1,1,1,8,1,2,1,2,8,2,8,16,1,8,2,4,2,8,1,8,1])
theorem col198 : Tall.check dd198 (yy198.take 231) 5 plan198 := by decide +kernel
theorem blockx198w0 : Blocked dd198 yy198 5 231 := terminal smallY198 (by decide +kernel) (Tall.checkSound smallD198 _ col198)
theorem thin198 : Thin dd198 yy198 5 := finalRows smallY198 blockx198w0
theorem limit198 : Span.Limit 12 5 Fast.src198 := Span.submitDirect iso198 Quick.cover198 thin198
#print axioms limit198
def dd199 : Bucket := Quick.dd199
def yy199 : Bucket := Quick.yy199
theorem iso199 : Span.HOK 12 Fast.src199 dd199 [] := by decide +kernel
theorem smallD199 : Tall.Small dd199 := by
  have a : dd199.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY199 : Tall.Small yy199 := by
  have a : yy199.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan199 : Tall.Proof := (.done [1,2,2,2,2,2,2,2,4,1,2,2,4,4,4,2,2,8,2,8,4,1,1,4,1,2,2,4,4,1,4,1,2,1,4,1,1,1,1,2,2,8,2,4,4,4,2,2,4,4,2,4,4,4,8,8,8,4,2,4,1,4,8,1,4,4,1,4,8,4,4,4,1,8,1,8,1,1,1,1,8,8,4,8,8,1,8,8,4,8,8,1])
theorem col199 : Tall.check dd199 (yy199.take 92) 5 plan199 := by decide +kernel
theorem blockx199w0 : Blocked dd199 yy199 5 92 := terminal smallY199 (by decide +kernel) (Tall.checkSound smallD199 _ col199)
theorem thin199 : Thin dd199 yy199 5 := finalRows smallY199 blockx199w0
theorem limit199 : Span.Limit 12 5 Fast.src199 := Span.submitDirect iso199 Quick.cover199 thin199
#print axioms limit199
def dd200 : Bucket := Quick.dd200
def yy200 : Bucket := [37904959,138814015,172106303,172237375,172114495,172179551,172179999,105005679,105923183,101867631,106053743,38822575,39068335,105923247,105930927,38953519,173154863,173163055,206717487,106061871,38879951,105988815,72434383,101794511,104940239,105923279,105972431,74531023,105988303,108019919,105071183,172180047,205734479,105988687,106103375,106119247,105988751,106119695,4612791,38560311,172761655,172769847,172183639,138818199,35261287,5661351,38953639,39084711,106061991,169478951,169485095,169486631,39608871,105071303,105988807,106103495,107106503,106119367,169478983,202070087,203642951,204101703,39011207,172180359,173163399,106119815,204363783,71911547,101343355,105070715,139020859,172761659,202064443,105071163,172180027,205734459,206127675,206129211,206129243,12700267,13716075,12946027,38111851,46238315,13437547,47254123,39586411,35283563,46252651,113361515,79807083,104972907,109167211,113295979,13845099,39010923,72565355,101925483,79905387,105071211,47268459,105988715,113328747,113345131,79808619,113346667,113361003,106119275,105988779,113361451,105988811,91308235,113361483,106119755,91310155,12802163,79911027,71522419,75716723,79779955,79845491,79894643,105060467,113318003,79906931,79908979,105074803,113332339,143330099,172165939,172169779,143346227,79910963,205740083,209934387,143346003,79910995,205740115,209934419,143346451,13212259,46242403,46701155,13834851,39000675,47258211,13486691,12962403,13421155,13847139,13470307,13484643,113361507,13228131,13850723,72570979,79911011,106109027,13486179,106123363,47254435,13486627,101925827,106119875,91310275,13474371,172792387,13490243,204363843,106120067,38953533,173154877,173163069,172183645,107090541,106960589,111154893,113252045,74531533,105988813,108020429,107091533,106119757,77755469,177219469,5661365,39608885,107091653,106119877,11149125,143334213,143346501,143350085,72439929,55646329,89200761,105977977,89213049,39014521,106123385,72568953,101929081,105074809,105992313,106057849,106107001,106119289,72381625,139988793,152571705,156241721,169355065,173541177,172067641,55642937,173542201,169485113,39593529,172762681,173549113,172071481,106123321,54891609,106123353,107091561,13736553,47290985,38902377,43096681,46242409,47225449,47258217,13748841,47286889,47288937,47301225,106021481,113361513,13752425,47290473,91297897,47304809,106123369,63965097,108009129,61904041,169486121,47290921,101827529,143345481,202065737,209930057,13442633,47290953,91293577,51583345,13850737,72570993,79911025,106109041,106123377,13639601,30412721,30416305,172071729,13835057,39000881,172170033,47258417,173153073,47290977,13486689,173579041,106054254,105988814,91308238,106119758,153303126,39608998,106119878,169486214,172762682,90260698,206128794,79938154,105103978,113361514,106119786,79911026,77952082,13486690,91297912,106123384,47290984,106152552,172202800,134957895,5851755,13191787,5098083,9292387,13224547,13453923,143346499,13486659,106037871,106054191,106054311,106119787,106054251,106103403,106119723,106107491,106119779,106103715,106119843,106054253,106107449,106119737,106107497,106119785,106043297,34759279,38945391,106054255,72499823,101859951,39010895,106119759,72565327,101925455,106054223,173163087,206717519,35283559,106054247,34816967,39011015,106119879,72565447,101925575,106054343,1788743,135940935,169493319,106119751]
theorem iso200 : Span.HOK 12 Fast.src200 dd200 [] := by decide +kernel
theorem smallD200 : Tall.Small dd200 := by
  have a : dd200.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY200 : Tall.Small yy200 := by
  have a : yy200.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan200 : Tall.Proof := (.done [4,2,4,4,4,2,4,4,4,2,8,4,4,4,4,4,4,4,4,2,1,5,4,8,8,4,1,8,1,8,8,4,8,4,4,8,4,4,4,4,4,4,2,4,4,2,4,4,4,4,4,4,4,8,1,1,2,8,4,2,2,16,8,8,4,8,16,1,4,2,1,4,2,8,4,2,8,1,1,1,1,1,1,1,1,1,1,2,1,3,1,8,1,2,1,4,4,4,2,8,1,4,2,1,1,1,1,8,1,1,1,8,2,4,8,1,3,1,2,1,1,1,1,1,1,2,2,8,1,1,1,1,1,1,2,2,1,1,2,2,1,1,1,1,1,1,3,1,1,2,1,2,2,1,1,1,1,1,1,2,1,1,16,1,8,1,1,1,16,8,4,4,4,2,8,8,16,8,8,8,8,4,8,2,4,4,4,8,8,2,2,2,2,1,1,1,1,1,1,3,2,1,2,1,2,1,2,8,1,16,1,4,4,1,1,1,4,4,4,4,1,1,1,2,8,1,3,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,8,8,8,16,4,1,8,2,2,2,1,1,8,16,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,4,8,8,8,16,4,8,4,4,8,8,1,8,1,8,2,2,1,16,8,1,8,1])
theorem col200 : Tall.check dd200 (yy200.take 296) 5 plan200 := by decide +kernel
theorem blockx200w3 : Blocked dd200 yy200 5 296 := terminal smallY200 (by decide +kernel) (Tall.checkSound smallD200 _ col200)
def pool200 : ℕ := 0xca6848ea1a434740d25a3806d2d1cca4858e61342c7229a163994d0b1c4a6858e21343c732921338869899d8a4849ea52424f3292127984d093c8a6849e653424f129a127984909bc8a484de652426f1292137884989bcca42f4265342693298934994d08e4ca62472652426d329a151994c0e8cca684c66531263329a115994c09acca484d6653426b3292153994908bcca404de0cdca43445a5a18335298c19394c608dca63026e531832529ac0b294d680b4b47521cd98194f09a05a334d065350782b88c3c0337298894ae8a44c35872329a1351b0709a8c8784d44c3c26a624a34d158513694984c74a1a2786329a16309718a9924670ac653424e2b8a06719450b38ca484dca589b21066e5308b4669854a436622d11b315218d98894c6cc41a63662a419b310e80ed887403ec41a03f6265350713298c38930d61c48a6b0e20d358711898cb895c41e245a334920cd1e49641a3a4b02d1d251168e92611c3c9168cd14a8689ca4761295267016a91e803d4994d41a45a3a0d25711869168cc34834761a4d8384d2651c269168e1348b4649a45a314d20d1ca691688d348b4269a458334d22919a69128cd348b4669a41a334d26621669329a82c8d165164ca6a072a419a3952c131ca93098e44b84c72a1a233952c059c8d442ce54831672a58073950c139ca5403ce52301e728580f392283a5c994d01e4ca620f26525079328a83c990d41e4c26a0f24535079329a83c894d41e4aa290f265118792a88c3c8d4461e48a2b0f288b5945445a5a2a22c6d141543e8a65342c53310b62897188d40acc56aa90278d2513a26994d0934cc42c9a67042cd328a16691c50b34d802d9a6a016cd3300b66998849b5486a0baa52423d529111e894988f4ca68706c2e5843066ec21a932690c19b348657148c3329a161984d0f0c19b94462d10ba3329a8318337218cca630c64c35863229ac31834d618c193b0c66c1c263066e1318336298c1a694c60ccca63062e5318337298c5a234c62531a630698d318b22698c58334c60c99a63445a589b20d614d886b0a64c35853445a4a9b20d60cd886b0664c35833445a519a90c68cd486166688b0b33360a839990d41cc986a0e64c348733608c39990c61cc98630e64c25873260ac39920d61cc886b0e64c35873061ac3995c5212cca684966c1c24b2b8a06599450b2cd83845665142ab329a0359b0701acd8310d64c1c86b360c1359b0509acca284d62d1426b321a135930d09acc2684d6453426b129a135834d09acd8184d6681c26b320e135930709acd8384d62c1c26b10d3135897029ac5a214d60cd0a6b160c535891629ac18b14d60d14a6b060e535b125216d8929076c49423b621a11da90d08ecc868476c0b423b526111da12528ecc8680f660a607b224a43db0b9601cca6850ea524387521a1c3894d0e1d854b08ec235847605ac23a8682d1cca6818e66250c7329816399450b1cc86858e25c622750d1493a8688c9d434164e65260a712a315389498a9c0acc54e21a0b67423194ba90d415d498846ea4c2237126311b81198adcca6841e651428f329a027994c093cca2849ec43424f521a127990d093cce0819e65140cf238a06799440b3cca0859e64142cf308a16791450b3cca2859e25142cf3293017b14908bd4a4845ea52222f1293117994182bcca0855e25422af1283157994901bcc24c0de650426f3212137a90d087d48680bea42423f522111fa90888fd08c447e242623f
def bias200 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped200 : pool200 = values yy200 := by decide +kernel
theorem total200 : bias200 = high yy200 := by decide +kernel
theorem count200 : 346=yy200.length := by decide +kernel
def chartx200w2 : Bins := [labels 38 0x124012301210120011501130104010301020101010000ff00fe00f200f100f000ef00ee00df00dd00cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c100b700ad00300013,labels 18 0x126011a011900f500f400f300de00db00da00d900d600d400d300d200c700c200b9000e,labels 19 0x1270118010d010b010a0109010801070106010500f600dc00d800d500ba00b800ac00ab00aa,labels 2 0x10c00f7]
theorem inspectx200w2 : compactInspect dd200 pool200 bias200 346 608835 305 1 296 5 chartx200w2 := by decide +kernel
theorem blockx200w2 : Blocked dd200 yy200 5 305 := singleStep smallD200 smallY200 shaped200 total200 count200 inspectx200w2 blockx200w3
def chartx200w1 : Bins := [labels 45 0x1220119010f010800fc00e500de00dc00da00d5013000a600a500a1009e00970096012e0094012d0093012c0092012b008e008d008c0087006800580054005300520051012a004f004e004d0047004600430029002800270003,labels 11 0x11a010700f500ee00b700a700990092008600770076,labels 9 0x121011500c000a8008a0042003d003c003b]
theorem inspectx200w1 : compactInspect dd200 pool200 bias200 346 106037793 322 2 305 5 chartx200w1 := by decide +kernel
theorem blockx200w1 : Blocked dd200 yy200 5 322 := singleStep smallD200 smallY200 shaped200 total200 count200 inspectx200w1 blockx200w2
def chartx200w0 : Bins := [labels 7 0x121011a011900de00da00cf004d,labels 7 0x12701230108010700f500dc00d5]
theorem inspectx200w0 : compactInspect dd200 pool200 bias200 346 1196615 346 2 322 5 chartx200w0 := by decide +kernel
theorem blockx200w0 : Blocked dd200 yy200 5 346 := singleStep smallD200 smallY200 shaped200 total200 count200 inspectx200w0 blockx200w1
theorem thin200 : Thin dd200 yy200 5 := finalRows smallY200 blockx200w0
def omit200 : Bucket := []
def perm200 : Bucket := [0,1,2,3,4,5,6,322,323,324,325,326,7,8,305,9,10,11,12,13,14,15,16,306,17,18,19,20,21,22,23,24,25,26,27,28,29,327,328,329,330,30,31,32,33,331,332,333,34,35,36,37,38,39,40,41,42,43,44,334,335,45,46,47,307,48,49,50,51,52,336,337,338,339,340,53,54,341,55,56,57,342,296,343,58,344,345,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,297,298,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,308,96,97,98,99,100,101,102,309,103,310,104,105,106,107,108,109,311,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,299,146,300,147,301,148,149,302,150,312,151,152,313,153,154,155,156,157,158,159,160,314,315,161,162,163,164,303,165,166,304,167,168,169,170,171,172,173,174,316,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,317,318,221,222,223,224,225,226,227,228,229,230,231,232,233,234,319,235,236,237,320,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,321,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295]
theorem choice200 : Span.exactList Quick.yy200 omit200 yy200 perm200 := by decide +kernel
theorem limit200 : Span.Limit 12 5 Fast.src200 := by
  apply Span.submit iso200 Quick.cover200 smallY200 choice200 thin200
  simp [omit200]
#print axioms limit200
end Ribbon
