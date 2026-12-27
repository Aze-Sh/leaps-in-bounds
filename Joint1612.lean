import Simples
import FamilyLists
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1612 : Bucket := [68292005,135533914,18421811,25568358,42517657,136997506,72135208,40968396,77677327,146899952,251788288,268304384]
def yy1612 : Bucket := [50498143,54659679,54691935,50637343,168200735,172362271,172394527,167942735,172104271,55185999,172136527,54798999,51024583,90343515,54799251,51024835,50615029,52695797,52711669,157569205,38165077,6740053,38171285,54686357,54817429,14958101,44318229,46415381,172446229,153407717,53252805,2085445,35607109,35623493,52572793,52572985,52603481,36088601,52603673,52734745,52573033,38412105,55185225,55187273,50492145,101077745,103158513,103174385,14827089,44187217,46284369,38171537,54686609,54817681,6700817,36060945,38158097,6794513,6780177,35025857,51540929,51672001,35558337,53253057,88262750,54799254,51024838,211362986,51137148,51137340,38427228,55200348,55202396,38427420,35040028,51555100,51686172,35539740,55200540,55202588,51137388,38427468,55200588,55202636,100948724,103029492,103045364,113400404,2083412,35605076,35621460,36446100,53219220,53221268,54686612,36477892,53253060,2022212,35543876,35560260,14342468,12376388,36084309,36477637,178559557,36088409,52734553,52734793,103254609,36477889,53251009,35798857,36088649,52603721,38027156,38171540,54817684,53250757,53218036,53251012]
theorem iso1612 : Span.HOK 12 F5.h4 dd1612 [] := by decide +kernel
theorem smallD1612 : Tall.Small dd1612 := by
  have a : dd1612.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1612 : Tall.Small yy1612 := by
  have a : yy1612.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem gate1612x0k8 : Quick.rowSet dd1612 yy1612 0 8 := by decide +kernel
theorem gate1612x8k8 : Quick.rowSet dd1612 yy1612 8 8 := by decide +kernel
theorem gate1612x0k16 : Quick.rowSet dd1612 yy1612 0 16 := Quick.splitTest (a:=8) (b:=8) gate1612x0k8 gate1612x8k8
theorem gate1612x16k8 : Quick.rowSet dd1612 yy1612 16 8 := by decide +kernel
theorem gate1612x24k8 : Quick.rowSet dd1612 yy1612 24 8 := by decide +kernel
theorem gate1612x16k16 : Quick.rowSet dd1612 yy1612 16 16 := Quick.splitTest (a:=8) (b:=8) gate1612x16k8 gate1612x24k8
theorem gate1612x0k32 : Quick.rowSet dd1612 yy1612 0 32 := Quick.splitTest (a:=16) (b:=16) gate1612x0k16 gate1612x16k16
theorem gate1612x32k8 : Quick.rowSet dd1612 yy1612 32 8 := by decide +kernel
theorem gate1612x40k8 : Quick.rowSet dd1612 yy1612 40 8 := by decide +kernel
theorem gate1612x32k16 : Quick.rowSet dd1612 yy1612 32 16 := Quick.splitTest (a:=8) (b:=8) gate1612x32k8 gate1612x40k8
theorem gate1612x48k8 : Quick.rowSet dd1612 yy1612 48 8 := by decide +kernel
theorem gate1612x56k8 : Quick.rowSet dd1612 yy1612 56 8 := by decide +kernel
theorem gate1612x48k16 : Quick.rowSet dd1612 yy1612 48 16 := Quick.splitTest (a:=8) (b:=8) gate1612x48k8 gate1612x56k8
theorem gate1612x32k32 : Quick.rowSet dd1612 yy1612 32 32 := Quick.splitTest (a:=16) (b:=16) gate1612x32k16 gate1612x48k16
theorem gate1612x0k64 : Quick.rowSet dd1612 yy1612 0 64 := Quick.splitTest (a:=32) (b:=32) gate1612x0k32 gate1612x32k32
theorem cover1612 : Quick.Exhausts dd1612 yy1612 := Quick.rowSound gate1612x0k64
def plan1612 : Tall.Proof := (.done [2,2,2,4,2,2,2,2,2,2,2,4,8,4,4,1,8,8,8,4,2,2,8,8,4,4,4,4,8,1,2,1,1,1,4,4,4,2,2,4,4,2,2,4,8,1,1,1,4,4,4,8,4,4,4,4,4,4,1,1,1,1,8,8,2,4,2,1,2,1,2,2,2,2,2,2,4,2,2,8,2,2,2,2,1,1,1,2,2,2,2,1,1,1,4,8,8,2,2,2,2,1])
theorem col1612 : Tall.check dd1612 (yy1612.take 102) 4 plan1612 := by decide +kernel
theorem blockx1612w4 : Blocked dd1612 yy1612 4 102 := terminal smallY1612 (by decide +kernel) (Tall.checkSound smallD1612 _ col1612)
def pool1612 : ℕ := 0x19645e20cb02bd0659158a344739412339ca0910fe506455692226ab491111fa48cb22f0445937826278a5119255a48c92a96444d54b2aa49a451164d62889a6954179b2880dad94410f4da208796d1003db68832c93c41164de20d09ce506582f2832c0f941160fca087e295043e94a801fca543612d2a189163d0c4835e86045af41a529a60d292d30494b69830c4b6c1a5298e0d292c7043c9638314ab1c189558e085aac70494b63834a525c1a5252e09296970618967830c4a7c64c92550c2a4f18688572c542c85e19649e0887a4f04628e78231273c110b39e0819dd4440cf5a222463f111131f888198fc44688e722342739112339c88b08f9445447ca20e23e51313287898984bc4c0ca5e230272f11a50ba48d283d244943e923223369192558c8c8aac6444d5632322aa59191199c8c88c9e443f248a21f524500fe9228cb24b15249a1caa4752151621f0a8a90f8541c87c2a34472951a1394a8919ca540cdb0aa2465a554b2285a8c9143d464825ea30452f518549e18d10ae4cac510b630a92c71a2154ba90a613c694249ea421a4f5014d27a91a207d48c143ea068a1f182550f8d0a217c68414be3028a5f
def bias1612 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1612 : pool1612 = values yy1612 := by decide +kernel
theorem total1612 : bias1612 = high yy1612 := by decide +kernel
theorem count1612 : 120=yy1612.length := by decide +kernel
def chartx1612w3 : Bins := [labels 11 0x6500640045004300410040003c0039002b001d000d,labels 24 0x54003d003b003a00380035003400330032002d002c0020001c001b0018001700160015001400130010000e000b0005,labels 21 0x62005e005900570053005200510050004f004e004d00490048004700460044002a0029000900080001]
theorem inspectx1612w3 : compactInspect dd1612 pool1612 bias1612 120 35949121 111 1 102 4 chartx1612w3 := by decide +kernel
theorem blockx1612w3 : Blocked dd1612 yy1612 4 111 := singleStep smallD1612 smallY1612 shaped1612 total1612 count1612 inspectx1612w3 blockx1612w4
def chartx1612w2 : Bins := [labels 9 0x6500540043004000210020001f001d000c,labels 5 0x2d001c001800130010]
theorem inspectx1612w2 : compactInspect dd1612 pool1612 bias1612 120 35793737 114 2 111 4 chartx1612w2 := by decide +kernel
theorem blockx1612w2 : Blocked dd1612 yy1612 4 114 := singleStep smallD1612 smallY1612 shaped1612 total1612 count1612 inspectx1612w2 blockx1612w3
def chartx1612w1 : Bins := [labels 9 0x64005a00590058004400430040001d0007,labels 6 0x6c00710024000d00040000]
theorem inspectx1612w1 : compactInspect dd1612 pool1612 bias1612 120 38024084 117 2 114 4 chartx1612w1 := by decide +kernel
theorem blockx1612w1 : Blocked dd1612 yy1612 4 117 := singleStep smallD1612 smallY1612 shaped1612 total1612 count1612 inspectx1612w1 blockx1612w2
def chartx1612w0 : Bins := [labels 9 0x64004a004300390032000d000600050004,labels 6 0x3a003800340033001c001b]
theorem inspectx1612w0 : compactInspect dd1612 pool1612 bias1612 120 53217988 120 2 117 4 chartx1612w0 := by decide +kernel
theorem blockx1612w0 : Blocked dd1612 yy1612 4 120 := singleStep smallD1612 smallY1612 shaped1612 total1612 count1612 inspectx1612w0 blockx1612w1
theorem thin1612 : Thin dd1612 yy1612 4 := finalRows smallY1612 blockx1612w0
theorem limit1612 : Span.Limit 12 4 F5.h4 := Span.submitDirect iso1612 cover1612 thin1612
#print axioms limit1612
end Ribbon
