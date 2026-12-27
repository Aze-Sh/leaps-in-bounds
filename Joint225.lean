import Simples
import FamilyLists
import ScreenGroup28
import ScreenGroup29
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd225 : Bucket := Quick.dd225
def yy225 : Bucket := Quick.yy225
theorem iso225 : Span.HOK 12 Fast.src225 dd225 [] := by decide +kernel
theorem smallD225 : Tall.Small dd225 := by
  have a : dd225.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY225 : Tall.Small yy225 := by
  have a : yy225.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan225 : Tall.Proof := (.done [1,1,4,1,1,2,2,2,1,1,1,2,3,8,1,1,1,2,8,2,1,1,1,2,8,2,2,8,2,2,1,1,1,1,1,2,2,1,2,2,1,1,1,4,1,1,4,2,4,8,1,1,1,1,4,8,4,1,8,4,4,4,2,4,2,4,4,4,4,1,1,1,2,1,4,2,4,2,2,2,2,2,4,2,2,2,2,1,8,2,8,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,4,1,2,1,3,1,1,1,1,1,2,1,1,1,2,1,1,1,1,16,4,4,4,1,1,8,8,8,2,1,2,1,1])
theorem col225 : Tall.check dd225 (yy225.take 139) 5 plan225 := by decide +kernel
theorem blockx225w0 : Blocked dd225 yy225 5 139 := terminal smallY225 (by decide +kernel) (Tall.checkSound smallD225 _ col225)
theorem thin225 : Thin dd225 yy225 5 := finalRows smallY225 blockx225w0
theorem limit225 : Span.Limit 12 5 Fast.src225 := Span.submitDirect iso225 Quick.cover225 thin225
#print axioms limit225
def dd226 : Bucket := Quick.dd226
def yy226 : Bucket := Quick.yy226
theorem iso226 : Span.HOK 12 Fast.src226 dd226 [] := by decide +kernel
theorem smallD226 : Tall.Small dd226 := by
  have a : dd226.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY226 : Tall.Small yy226 := by
  have a : yy226.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan226 : Tall.Proof := (.done [8,1,4,2,2,4,2,8,4,4,2,4,2,1,1,1,2,2,2,2,8,1,8,1,1,2,2,2,1,3,16,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,8,8,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,8,1,1,1,1,1,2,4,2,4,1,1,2,2,4,2,2,2,4,4,2,8,4,1,4,1,9,1,1,1,1,1,1,1,4,4,1,4,1,2,2,3,2,3,1,1,1,4,3,2,1,1,1,1,1,2,2,4,2,1,1,1,1,1,1,1,1,2,2,4,8,4,4,4,1,2,8,2,4,1,1,8,4,8,4,2,1,4,1,1,4,2,2,8,2,18,2,16,2,2,2,2,16,2,1,1,4,2,2,2,16,1,1,1,2,2,2,4,4,4,4,4,4,2,4,4,4,4,2,2,4,2,4,8,4,2,2,1,1,1,1,4,1,1,1,4,4,4,4,2,1,1,1,1,1,1,8,8,1,1,4,2,2,1,1,8,8,2,2,1,1,1,2,1,1,2,8,1,1,2,1,1,1,1,8,2,2,16])
theorem col226 : Tall.check dd226 (yy226.take 263) 5 plan226 := by decide +kernel
theorem blockx226w0 : Blocked dd226 yy226 5 263 := terminal smallY226 (by decide +kernel) (Tall.checkSound smallD226 _ col226)
theorem thin226 : Thin dd226 yy226 5 := finalRows smallY226 blockx226w0
theorem limit226 : Span.Limit 12 5 Fast.src226 := Span.submitDirect iso226 Quick.cover226 thin226
#print axioms limit226
def dd227 : Bucket := Quick.dd227
def yy227 : Bucket := [154153055,160702559,39884959,138579151,159556687,205688007,12590811,75505371,79695579,79697627,79698651,79699163,159396699,159458651,96537691,39950491,74520731,103880859,107026587,107055259,172070171,79699659,205688011,205752523,205753419,79699667,68640979,155405395,44305085,7419965,44829277,39950493,40474653,176425709,139605101,171061357,13018669,172135629,155427917,40540237,77867701,111413941,111420085,210004533,96870965,210069557,79964885,105519317,71772373,80029909,80095445,101533909,59515733,159983957,72116821,205810261,206072405,74197589,72181845,205875285,206137429,96872533,80095893,7051413,40474773,40540309,107550869,101566613,107579541,8075285,8099861,13494293,8103957,209988325,210053349,203713125,204759653,96871973,204761637,101566661,52020549,74213957,107595845,77667001,111413945,103880889,12656441,12662585,12920633,12663609,13704505,80023097,80029241,80030265,205859385,210053689,80022233,159976793,96544345,80030297,205859417,210053721,107547225,210045673,80030313,205859433,210053737,13705001,79765297,80029489,96544561,96741169,96871985,210070065,80030417,72182353,205875793,206137937,8099985,13493777,6020113,210053857,137654382,170169518,6872142,77602490,77862586,111412922,111416506,103880890,142963770,96735962,13229082,13489178,204759658,10937898,7064650,92677810,160707298,96872660,77864632,12924728,13442616,210070072,205875800,13491224,96872240,71311067,79699547,79765049,79699673,79699674,73932378,72162872,80027192,73997880,74194488,79699675,79699611]
theorem iso227 : Span.HOK 12 Fast.src227 dd227 [] := by decide +kernel
theorem smallD227 : Tall.Small dd227 := by
  have a : dd227.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY227 : Tall.Small yy227 := by
  have a : yy227.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan227 : Tall.Proof := (.done [2,2,2,8,4,8,1,8,4,1,1,8,1,4,4,2,2,2,2,2,4,1,8,8,8,1,16,8,1,2,2,2,2,16,8,8,4,8,8,8,2,2,2,1,16,4,16,2,2,2,16,2,4,4,16,16,16,2,16,16,16,16,16,8,2,8,2,2,2,8,2,16,2,16,16,16,16,16,16,16,8,16,16,2,2,2,4,4,4,4,4,16,16,16,1,1,16,4,4,4,4,4,8,16,4,4,16,8,8,16,4,4,4,1,16,16,16,16,8,4,8,16,1,1,8,1,1,1,1,2,1,1,1,4,1,1,8,1,1,16,1,1,1,1,16,4,4])
theorem col227 : Tall.check dd227 (yy227.take 147) 5 plan227 := by decide +kernel
theorem blockx227w2 : Blocked dd227 yy227 5 147 := terminal smallY227 (by decide +kernel) (Tall.checkSound smallD227 _ col227)
def pool227 : ℕ := 0x13007a6c9803db646c1e382348f1c131478e089a3c704681e5a2600f6d13007b649823c724c01e5b2200f6d97189cc019bb830c456a58642b51c033478e018a6e704a41eb82e3146a2650cb88b0c4d6406bcc4a053731530d189a819ba8340c9dc1a2e2096d2215d0e8c6231746a414ba352035d12905ae89403d74068dc4e5124a5720d1c1b990a55c205bdc11066f30881ee6245892d4a2c456a51226b5289314ab4590ad4625c626312e2139897049cc498a4e624c11f310688f94b214a9a588a54d24c52a69642857499a4296590a54b2c452a59262952c970499653121ab24c50ad9642951cb114a8e498a54724c52639262871c834474e418276720c527390609b9c83047ce4c6231726a40ab92508d5c99a721148d8d48a319c545306e462b0d1a894b8c4c4ac3462656123532b214a39590855ca07ba815066f40a81ee60540f6702a6698895306e44a99a462544d5312a2699895035cc4a9318aa54b8c50aac496855622b42a9135a1548d854aac486a55622352a9131a95531252aa38c2355306a46a9318a35498a51aa44728d53250c6a9310ab5590ad06a5c62235642351a9a908ad4d48156a4a42ab51354c26a50e9135485299a0c6a62d5191836a148d1b550815da269981d130cc4e8ab029740e2707a2a40abd4a1a629905d834c9803da6c438c4b621c465b10a332c9803d96a41951b330c44d9984626cc623136471189b130cc4d9704316d3024ab6980335b2600e6d93006b6c9802db64c00edb2400f6d83007b6d885198e982a44f42146678982627d32840be930305f
def bias227 : ℕ := 0x3ffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped227 : pool227 = values yy227 := by decide +kernel
theorem total227 : bias227 = high yy227 := by decide +kernel
theorem count227 : 159=yy227.length := by decide +kernel
def chartx227w1 : Bins := [labels 11 0x8a00870086007b007a004c002d0023002200010000,labels 18 0x7600520050004f004a004400430040003f003d003c003b0033003100300025001a0017,labels 14 0x8b00480047004600450041003500340032002c0027002600240004,labels 2 0x3a002a]
theorem inspectx227w1 : compactInspect dd227 pool227 bias227 159 71310872 157 1 147 5 chartx227w1 := by decide +kernel
theorem blockx227w1 : Blocked dd227 yy227 5 157 := singleStep smallD227 smallY227 shaped227 total227 count227 inspectx227w1 blockx227w2
def chartx227w0 : Bins := [labels 6 0x520050004f004800350034,labels 4 0x86007a004c0023]
theorem inspectx227w0 : compactInspect dd227 pool227 bias227 159 79699611 159 2 157 5 chartx227w0 := by decide +kernel
theorem blockx227w0 : Blocked dd227 yy227 5 159 := singleStep smallD227 smallY227 shaped227 total227 count227 inspectx227w0 blockx227w1
theorem thin227 : Thin dd227 yy227 5 := finalRows smallY227 blockx227w0
def omit227 : Bucket := []
def perm227 : Bucket := [0,1,2,3,4,5,6,157,147,7,8,9,10,11,12,13,148,14,158,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,149,91,92,93,94,95,150,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,151,131,152,132,133,134,135,136,137,138,139,140,141,142,153,154,155,156,143,144,145,146]
theorem choice227 : Span.exactList Quick.yy227 omit227 yy227 perm227 := by decide +kernel
theorem limit227 : Span.Limit 12 5 Fast.src227 := by
  apply Span.submit iso227 Quick.cover227 smallY227 choice227 thin227
  simp [omit227]
#print axioms limit227
def dd228 : Bucket := Quick.dd228
def yy228 : Bucket := Quick.yy228
theorem iso228 : Span.HOK 12 Fast.src228 dd228 [] := by decide +kernel
theorem smallD228 : Tall.Small dd228 := by
  have a : dd228.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY228 : Tall.Small yy228 := by
  have a : yy228.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan228 : Tall.Proof := (.done [8,2,2,8,1,8,1,8,4,8,1,1,1,1,1,1,1,2,6,2,2,2,2,4,4,2,2,2,2,2,2,6,2,4,4,8,1,2,6,14,10,4,6,2,4,6,8,2,2,10,8,2,2,8,10,8,2,2,2,4,2,6,16,2,2,8,2,4,4,6,2,2,2,2,4,12,4,4,4,4,2,2,4,8,4,1,1,4,1,5,1,1,9,1,1,4,12,8,4,8,1,1,8,1,1,2,6,2,4,2,1,1,1,2,2,8,2,8,8,1,1,1,4,2,16,4,8,12,4,8,4,12,8,4,8,8,24,8,8,8,8,4,4,8,8,4,12,8,4,4,8,8,8,8,8,8,1,4,4,8,4,6,8,4,2,2,4,8,4,8,8,2,4,1,1,8,4,4,4,4,8,8,8,4,6,8,2,8,2,8,8,2,2,2,4,8,2,4,16,4,4,4,8,1,1,4,16,2,4,4,1,4,4,4,4,8,8,8,4,4,4,4,2,8,1,1,1,9,1,1,1,8,2,6,2,2,8,8,1,1,1,1,8,8,8,8,8,8,16,4,2,4,16,1,1,16,1,2,4,4,8,8,8,8,1,4,4,8,8,2,16,8,2,2,2,2,2,2,2,2,10,2,2,2,2,2,2,2,4,1,1,8,2,1,4,8,8,1,8,2,2,1,1,2,1,16,1,1,2,1,2,8,8,2,8,4,2,2,8,2,4,8,2,2,2,2,2,2,2,1,1,2,2,16,4,4,4,2,2,2,4,2,2,2,2,2,2,1,8,2,2,4,4,4,4,4,4,4,4,4,2,2,2,6,2,2,2,2,2,2,2,4,4,4,2,2,4,2,2,1,1,4,2,2,4,8,4,8,8,4,8,8,2,2,4,4,2,8,8,2,4,4,4,2,2,16,16,16,1,2,1,1,2,16,2,2,2,16,2,2,2,4,16,4,4,4,12,8,4,8,16,8,4,4,2,4,1,1,16,4,8,8,8,4,4,8,8,4,4,16,8,16,16,4,16,1,1,8,2,2,2,4])
theorem col228 : Tall.check dd228 (yy228.take 462) 5 plan228 := by decide +kernel
theorem blockx228w0 : Blocked dd228 yy228 5 462 := terminal smallY228 (by decide +kernel) (Tall.checkSound smallD228 _ col228)
theorem thin228 : Thin dd228 yy228 5 := finalRows smallY228 blockx228w0
theorem limit228 : Span.Limit 12 5 Fast.src228 := Span.submitDirect iso228 Quick.cover228 thin228
#print axioms limit228
def dd229 : Bucket := Quick.dd229
def yy229 : Bucket := Quick.yy229
theorem iso229 : Span.HOK 12 Fast.src229 dd229 [] := by decide +kernel
theorem smallD229 : Tall.Small dd229 := by
  have a : dd229.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY229 : Tall.Small yy229 := by
  have a : yy229.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan229 : Tall.Proof := (.done [1,1,1,8,8,1,2,1,1,1,1,1,8,4,1,4,1,1,1,1,3,1,1,1,1,1,1,2,1,1,1,1,1,1,1,4,1,1,1,2,2,2,1,1,1,3,1,1,1,1,1,2,1,2,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,2,1,2,1,1,1,1,2,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,8,1,1,1,1,2,1,1,4,4,4,2,2,8,8,8,4,1,2,1,2,2,2,2,2,1,1,2,1,3,2,2,1,2,1,3,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,4,4,1,8,8,1,1,2,2,4,1,4,8,4,8,2,2,2,1,1,1,1,1,1,2,8,1,1,1,4,1,1,8,1,1,8,2,2,2,2,2,2,2,2,1,1,2,2,1,3,1,1,1,2,2,1,2,2,2,2,1,1,2,2,2,1,1,2,1,4,2,2,2,1,1,1,1,1,1,8,1,1])
theorem col229 : Tall.check dd229 (yy229.take 239) 5 plan229 := by decide +kernel
theorem blockx229w0 : Blocked dd229 yy229 5 239 := terminal smallY229 (by decide +kernel) (Tall.checkSound smallD229 _ col229)
theorem thin229 : Thin dd229 yy229 5 := finalRows smallY229 blockx229w0
theorem limit229 : Span.Limit 12 5 Fast.src229 := Span.submitDirect iso229 Quick.cover229 thin229
#print axioms limit229
def dd230 : Bucket := Quick.dd230
def yy230 : Bucket := Quick.yy230
theorem iso230 : Span.HOK 12 Fast.src230 dd230 [] := by decide +kernel
theorem smallD230 : Tall.Small dd230 := by
  have a : dd230.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY230 : Tall.Small yy230 := by
  have a : yy230.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan230 : Tall.Proof := (.done [4,6,2,2,4,8,2,4,4,1,2,4,1,1,1,1,1,1,1,1,2,1,1,2,1,1,2,1,16,1,1,4,1,1,1,2,1,1,16,8,1,1,8,1,1,1,2,1,8,1,1,1,2,1,1,8,2,1,16,4,1,16,8,8,8,4,1,8,1,8,8,1,1,4,16,8,1,1,1,2,16,3,16,16,1,2,16,4,4,8,1,2,2,1,1,1,1,1,1,1,1,1,16,8,16,16,1,1,1,1,1,1,16,1,1,1,1,1,2,8,2,1,8,1,2,1,2,1,4,4,4,8,4,1,2,2,2,2,2,2,2,2,2,2,16,4,2,4,4,4,2,2,2,8])
theorem col230 : Tall.check dd230 (yy230.take 154) 5 plan230 := by decide +kernel
theorem blockx230w0 : Blocked dd230 yy230 5 154 := terminal smallY230 (by decide +kernel) (Tall.checkSound smallD230 _ col230)
theorem thin230 : Thin dd230 yy230 5 := finalRows smallY230 blockx230w0
theorem limit230 : Span.Limit 12 5 Fast.src230 := Span.submitDirect iso230 Quick.cover230 thin230
#print axioms limit230
def dd231 : Bucket := Quick.dd231
def yy231 : Bucket := Quick.yy231
theorem iso231 : Span.HOK 12 Fast.src231 dd231 [] := by decide +kernel
theorem smallD231 : Tall.Small dd231 := by
  have a : dd231.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY231 : Tall.Small yy231 := by
  have a : yy231.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan231 : Tall.Proof := (.done [4,4,4,4,4,4,2,1,1,1,2,1,2,4,4,2,2,2,1,4,4,4,4,4,1,1,2,1,1,1,1,4,4,2,4,16,6,4,16,4,16,2,2,16,16,16,1,4,2,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,2,2,1,3,1,3,1,1,17,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,8,16,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,1,16,2,1,3,2,1,1,1,1,1,1,2,1,1,8,8,1,8,8,1,2,1,1,2,3,16,3,1,1,1,2,3,1,1,1,1,1,1,2,2,2,2,2,2,1,3,1,1,1,1,1,1,1,1,2,2,1,16,1,1,1,1,1,1,1,1,1,2,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,2,4,16,16,16,2,4,16,4,4,4,4,4,4,4,4,1,2,3,2,3,1,2,3,1,1,1,1,1,1,1,1,2,2,2,1,1,2,1,1,16,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,2,2,2,2,1,1,2,2,8,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,4,2,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,8,1,2,2,2,1,1,1,2,2,2,1,1,1,1,1,1,8,1,1,8,1,1,2,1,1,1,1,1,8,8,2,16,4,4,4,4,1,8,1,16,4,4,6,2,4,2,8,4,2,2,8,2,2,4,4,8,16,16,16,2,1,16,16,16,16,16,2,16,3,1,1,1,1,1,1,1,2,2,2,8,1,1,1,2,8,1,1,2,1,1,1,1,2,4,2,16,2,1,1,1,1,1,8,8,16,1])
theorem col231 : Tall.check dd231 (yy231.take 436) 5 plan231 := by decide +kernel
theorem blockx231w0 : Blocked dd231 yy231 5 436 := terminal smallY231 (by decide +kernel) (Tall.checkSound smallD231 _ col231)
theorem thin231 : Thin dd231 yy231 5 := finalRows smallY231 blockx231w0
theorem limit231 : Span.Limit 12 5 Fast.src231 := Span.submitDirect iso231 Quick.cover231 thin231
#print axioms limit231
def dd232 : Bucket := Quick.dd232
def yy232 : Bucket := Quick.yy232
theorem iso232 : Span.HOK 12 Fast.src232 dd232 [] := by decide +kernel
theorem smallD232 : Tall.Small dd232 := by
  have a : dd232.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY232 : Tall.Small yy232 := by
  have a : yy232.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan232 : Tall.Proof := (.done [2,2,1,1,2,1,2,2,2,1,2,2,2,1,1,2,2,2,2,1,2,2,2,1,2,2,2,2,1,2,2,4,8,2,2,2,2,2,8,4,2,8,10,2,2,2,8,2,2,1,8,8,8,4,8,1,2,8,1,2,8,8,1,1,3,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,2,1,1,1,1,2,1,8,1,8,1,16,1,1,1,1,3,1,1,1,1,4,1,1,1,1,1,1,1,1,1,8,10,2,8,8,2,2,8,4,1,4,4,8,4,1,16,1,1,1,2,1,8,4,2,1,1,8,8,4,8,8,2,4,8,2,2,2,8,2,2,2,2,8,8,8,1,2,2,1,1,4,2,2,4,16,4,4,1,1,1,2,10,2,2,2,2,2,8,8,8,8,8,8,8,8,8,8,2,2,2,2,8,8,1,1,16,1,16,4,4,4,1,1,4,4,4,4,4,4,4,1,2,1,8,8,1,1,1,2,2,8,8,4,2,1,4,8,2,2,4,4,4,2,4,2,1,4,8,2,1,1,8,8,8,1,1,8,1,1,1,1,1,2,1,8,4,4,4,1,4,8,8,2,8,4,4,4])
theorem col232 : Tall.check dd232 (yy232.take 277) 5 plan232 := by decide +kernel
theorem blockx232w0 : Blocked dd232 yy232 5 277 := terminal smallY232 (by decide +kernel) (Tall.checkSound smallD232 _ col232)
theorem thin232 : Thin dd232 yy232 5 := finalRows smallY232 blockx232w0
theorem limit232 : Span.Limit 12 5 Fast.src232 := Span.submitDirect iso232 Quick.cover232 thin232
#print axioms limit232
def dd233 : Bucket := Quick.dd233
def yy233 : Bucket := Quick.yy233
theorem iso233 : Span.HOK 12 Fast.src233 dd233 [] := by decide +kernel
theorem smallD233 : Tall.Small dd233 := by
  have a : dd233.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY233 : Tall.Small yy233 := by
  have a : yy233.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan233 : Tall.Proof := (.done [1,8,4,2,4,2,4,8,1,1,8,1,1,1,2,4,2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,1,2,1,2,1,2,4,4,4,2,4,4,4,8,4,2,1,8,1,1,4,4,1,2,2,4,2,8,1,2,8,8,8,1,5,1,8,1,1,1,1,1,1,8,4,4,1,1,4,1,8,8,8,1,8,8,1,2,2,2,8,8,8,2,1,2,1,2,2,8,8,8,1,1,1,1,3,1,1,1,1,1,1,1,1,1,8,1,8,2,1,1,1,4,1,8,1,1,1,4,1,2,1,1,4,4,8,1,1])
theorem col233 : Tall.check dd233 (yy233.take 140) 5 plan233 := by decide +kernel
theorem blockx233w0 : Blocked dd233 yy233 5 140 := terminal smallY233 (by decide +kernel) (Tall.checkSound smallD233 _ col233)
theorem thin233 : Thin dd233 yy233 5 := finalRows smallY233 blockx233w0
theorem limit233 : Span.Limit 12 5 Fast.src233 := Span.submitDirect iso233 Quick.cover233 thin233
#print axioms limit233
def dd234 : Bucket := Quick.dd234
def yy234 : Bucket := Quick.yy234
theorem iso234 : Span.HOK 12 Fast.src234 dd234 [] := by decide +kernel
theorem smallD234 : Tall.Small dd234 := by
  have a : dd234.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY234 : Tall.Small yy234 := by
  have a : yy234.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan234 : Tall.Proof := (.done [8,8,2,4,8,4,4,8,4,4,1,1,1,4,4,4,4,8,4,4,4,4,4,4,1,4,4,4,1,1,8,4,6,4,2,2,2,4,2,4,1,2,1,8,1,8,8,8,8,8,8,1,3,1,1,1,2,16,1,1,1,8,8,1,1,1,8,2,6,2,2,2,2,2,8,2,2,2,2,2,8,1,1,2,2,4,1,2,2,2,8,2,2,2,4,2,2,2,2,2,2,2,6,2,2,2,2,1,2,2,1,3,1,2,2,2,2,1,1,2,1,1,1,2,2,2,1,1,2,2,2,1,1,2,2,16,2,2,2,2,8,1,2,1,1,2,8,1,1,2,1,2,2,4,2,2,2,1,4,16,1,1,4,4,4,4,4,4,4,4,4,4,4,4,2,2,2,2,4,1,1,1,2,2,6,2,4,2,2,2,2,4,2,2,2,4,1,1,4,1,1,4,2,1,1,4,1,4,16,4,1,4,8,4,8,8,2,2,2,2,2,4,8,4,8,1,1,1,4,4,8,2,1,1,1,2,8,8,2,1,2,2,1,1,4])
theorem col234 : Tall.check dd234 (yy234.take 245) 5 plan234 := by decide +kernel
theorem blockx234w0 : Blocked dd234 yy234 5 245 := terminal smallY234 (by decide +kernel) (Tall.checkSound smallD234 _ col234)
theorem thin234 : Thin dd234 yy234 5 := finalRows smallY234 blockx234w0
theorem limit234 : Span.Limit 12 5 Fast.src234 := Span.submitDirect iso234 Quick.cover234 thin234
#print axioms limit234
def dd235 : Bucket := Quick.dd235
def yy235 : Bucket := Quick.yy235
theorem iso235 : Span.HOK 12 Fast.src235 dd235 [] := by decide +kernel
theorem smallD235 : Tall.Small dd235 := by
  have a : dd235.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY235 : Tall.Small yy235 := by
  have a : yy235.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan235 : Tall.Proof := (.done [1,9,1,1,8,1,8,1,1,8,16,16,1,16,8,2,8,2,1,1,1,1,8,1,1,2,1,3,1,2,2,1,2,2,1,8,1,1,1,8,8,8,8,2,2,2,2,1,2,1,16,1,2,2,1,1,8,1,2,16,1,2,8,8,1,16,1,1,1,1,1,1,1,2,1,1,1,1,2,2,4,2,2,2,2,2,2,1,2,1,2,8,1,2,2,2,2,4,1,4,4,4,4,4,4,4,1,1,1,1,4,8,4,16,4,4,2,2,1,1])
theorem col235 : Tall.check dd235 (yy235.take 120) 5 plan235 := by decide +kernel
theorem blockx235w0 : Blocked dd235 yy235 5 120 := terminal smallY235 (by decide +kernel) (Tall.checkSound smallD235 _ col235)
theorem thin235 : Thin dd235 yy235 5 := finalRows smallY235 blockx235w0
theorem limit235 : Span.Limit 12 5 Fast.src235 := Span.submitDirect iso235 Quick.cover235 thin235
#print axioms limit235
def dd236 : Bucket := Quick.dd236
def yy236 : Bucket := Quick.yy236
theorem iso236 : Span.HOK 12 Fast.src236 dd236 [] := by decide +kernel
theorem smallD236 : Tall.Small dd236 := by
  have a : dd236.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY236 : Tall.Small yy236 := by
  have a : yy236.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan236 : Tall.Proof := (.done [4,2,1,4,4,1,1,2,1,1,4,4,4,2,1,1,1,1,1,1,4,4,1,8,1,1,1,2,1,8,1,1,1,8,8,1,2,1,1,1,3,1,1,1,1,8,1,8,1,1,2,2,1,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,4,1,2,1,1,4,8,4,4,1,2,2,2,2,2,2,1,1,2,8,3,2,1,2,1,1,1,1,2,8,1,1,2,8,16,2,2,4,1,4,2,2,2,2,2,1,8,1,1,1,8,8,4,1,1,4,8,2,1,4,1,1,8,8,8,8,4,8,1,8,2,1])
theorem col236 : Tall.check dd236 (yy236.take 141) 5 plan236 := by decide +kernel
theorem blockx236w0 : Blocked dd236 yy236 5 141 := terminal smallY236 (by decide +kernel) (Tall.checkSound smallD236 _ col236)
theorem thin236 : Thin dd236 yy236 5 := finalRows smallY236 blockx236w0
theorem limit236 : Span.Limit 12 5 Fast.src236 := Span.submitDirect iso236 Quick.cover236 thin236
#print axioms limit236
end Ribbon
