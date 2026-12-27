import Simples
import FamilyLists
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1476 : Bucket := [18098953,38024341,25317802,19433123,35326108,138563154,69666148,71866695,143463032,15852416,251788288,268304384]
def yy1476 : Bucket := [26240095,144844063,93348895,154280991,210904095,170011183,154215503,160506959,53560399,59851855,211888271,178399759,77621815,76827191,111176231,178399783,110381607,101991739,36980059,93348955,110380123,61097051,204501195,171200715,103895627,111176243,110381619,103895603,20095101,68339261,85091389,202548285,154312765,144876829,76727837,35809901,170043501,52611181,154312813,44198477,178432077,61130829,26764405,76727861,93873205,143829221,44198501,178432101,89284729,56778873,89301113,56795257,206880953,102024505,37012825,110412889,103311593,205021417,174612841,171233609,111700553,70805745,93873265,111700081,205025457,110413361,136620350,137675070,144876830,170174766,174612782,171229486,137654478,154316878,171233358,205025422,178432270,102024506,170174778,171229498,76850394,37012826,110412890,21962624,171196731,20078717,20103293,171229497,19948639,27288671,102787631,111176207,210936861,210936885,210936862,89309305,56803449,27576413,61130841,161555535,60900431,20099166,154316830,206848315,206880830,202515519,210904119,210839607,202548286,206856254,206872638,210936886,205025334,203500079,204548151,211888183,174088507,140796222,103891503,70339127,137642303,170942575,171196719,171000367,204554799,137675069,154296381,154320957,137912557,154296429,154321005,205021357,171229485,69233215,204496959,77621791,87057439,94397471,103833723,106979643,207642939,102787643,70283483,87057499,94397531,204501147,111176219]
theorem iso1476 : Span.HOK 12 F5.h2 dd1476 [] := by decide +kernel
theorem smallD1476 : Tall.Small dd1476 := by
  have a : dd1476.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1476 : Tall.Small yy1476 := by
  have a : yy1476.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem gate1476x0k8 : Quick.rowSet dd1476 yy1476 0 8 := by decide +kernel
theorem gate1476x8k8 : Quick.rowSet dd1476 yy1476 8 8 := by decide +kernel
theorem gate1476x0k16 : Quick.rowSet dd1476 yy1476 0 16 := Quick.splitTest (a:=8) (b:=8) gate1476x0k8 gate1476x8k8
theorem gate1476x16k8 : Quick.rowSet dd1476 yy1476 16 8 := by decide +kernel
theorem gate1476x24k8 : Quick.rowSet dd1476 yy1476 24 8 := by decide +kernel
theorem gate1476x16k16 : Quick.rowSet dd1476 yy1476 16 16 := Quick.splitTest (a:=8) (b:=8) gate1476x16k8 gate1476x24k8
theorem gate1476x0k32 : Quick.rowSet dd1476 yy1476 0 32 := Quick.splitTest (a:=16) (b:=16) gate1476x0k16 gate1476x16k16
theorem gate1476x32k8 : Quick.rowSet dd1476 yy1476 32 8 := by decide +kernel
theorem gate1476x40k8 : Quick.rowSet dd1476 yy1476 40 8 := by decide +kernel
theorem gate1476x32k16 : Quick.rowSet dd1476 yy1476 32 16 := Quick.splitTest (a:=8) (b:=8) gate1476x32k8 gate1476x40k8
theorem gate1476x48k8 : Quick.rowSet dd1476 yy1476 48 8 := by decide +kernel
theorem gate1476x56k8 : Quick.rowSet dd1476 yy1476 56 8 := by decide +kernel
theorem gate1476x48k16 : Quick.rowSet dd1476 yy1476 48 16 := Quick.splitTest (a:=8) (b:=8) gate1476x48k8 gate1476x56k8
theorem gate1476x32k32 : Quick.rowSet dd1476 yy1476 32 32 := Quick.splitTest (a:=16) (b:=16) gate1476x32k16 gate1476x48k16
theorem gate1476x0k64 : Quick.rowSet dd1476 yy1476 0 64 := Quick.splitTest (a:=32) (b:=32) gate1476x0k32 gate1476x32k32
theorem cover1476 : Quick.Exhausts dd1476 yy1476 := Quick.rowSound gate1476x0k64
def plan1476 : Tall.Proof := (.done [2,4,2,2,2,1,2,2,2,8,4,4,4,1,4,4,1,1,8,2,8,8,2,1,8,4,8,8,2,8,2,2,2,4,8,4,4,4,2,2,4,1,2,8,2,2,4,4,2,2,2,4,1,8,8,8,1,2,4,8,4,2,2,4,2,8,1,8,4,1,1,8,2,2,8,2,4,1,4,8,2,8,8,1])
theorem col1476 : Tall.check dd1476 (yy1476.take 84) 4 plan1476 := by decide +kernel
theorem blockx1476w14 : Blocked dd1476 yy1476 4 84 := terminal smallY1476 (by decide +kernel) (Tall.checkSound smallD1476 _ col1476)
def pool1476 : ℕ := 0x1a81a86d860e1365a0645b298322d90c1c36cc40d476c60613b330309d98c181ecb40c83e530641f250350fb0c180fc840d47ea34c12d61c3056a4cb01b5264c0da83860ed499601ea4c980f5069827ac31422f518a117a8d104bd460c0de834413f218a51b98c508bd0c8c27ca60613b650941bb0c4a0dd842545ec387036649521b315280f98a8c07cc12a43e648941bb24890dd824487ec54c03e62a209da4cac07826560bc3a1444f4d092278e93216434990ba362c0792a9603cb24a9079925486ac92a41d35035079881a8bc340c8be130645f51a609c84cb01f4264c0faa34413b0a78fc01a5311684698ab4494a4da51a609d2892a4e8c298a74aa2a90e61c384728d34139265609c83470ce51a609729a184b9449525c8a2a51e41a609f2092a4f8d298c62c3870b13543438966191c4870d1e26a86a4951a68a4a9a185a5870c1d262868e934a622c88d31564c298a72c54c0b91b1503c954a81e46c4c0f2552607955154328a89a99512551ca5986435249631a866191d4749909aaa2a84d1513526a4ca81b464590daa22a86d1113536924b18751454a3a932a03d609521e944990f48258c7a132a07d318a9199a5128ccd40d466631524b51a2865b0c1c32c74888b6694445b2c8322d88d1156cc288a766944a2755115139a81a89c928946e4a06a375511507b284a23c722889e331444f4c89227a4c4913d444545ec92241f499120f9641907d1444a3e190645f
def bias1476 : ℕ := 0x3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1476 : pool1476 = values yy1476 := by decide +kernel
theorem total1476 : bias1476 = high yy1476 := by decide +kernel
theorem count1476 : 147=yy1476.length := by decide +kernel
def chartx1476w13 : Bins := [labels 12 0x41003e003c002c002b002a00290027001a00150010000d,labels 9 0x4c004900450044002d00280021000b0001,labels 2 0x53000a]
theorem inspectx1476w13 : compactInspect dd1476 pool1476 bias1476 147 3162169 88 1 84 4 chartx1476w13 := by decide +kernel
theorem blockx1476w13 : Blocked dd1476 yy1476 4 88 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w13 blockx1476w14
def chartx1476w12 : Bins := [labels 12 0x4e004c0049004500440042003b00360057002900250056,labels 8 0x530050003e0035002b0022001d001a,labels 3 0x4100370034]
theorem inspectx1476w12 : compactInspect dd1476 pool1476 bias1476 147 2121743 92 1 88 4 chartx1476w12 := by decide +kernel
theorem blockx1476w12 : Blocked dd1476 yy1476 4 92 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w12 blockx1476w13
def chartx1476w11 : Bins := [labels 10 0x5300480046003d0038001b0018001700110005,labels 13 0x51004f004a0047003b00360057002900150012005400090008,labels 13 0x3f003c003a00330031002e0027002500230019000e005b005a]
theorem inspectx1476w11 : compactInspect dd1476 pool1476 bias1476 147 210936852 95 1 92 4 chartx1476w11 := by decide +kernel
theorem blockx1476w11 : Blocked dd1476 yy1476 4 95 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w11 blockx1476w12
def chartx1476w10 : Bins := [labels 13 0x4c0045003c001900170010000f000e000d000c000b005b000a,labels 7 0x4b004a00480040001b00180016,labels 1 0x1a]
theorem inspectx1476w10 : compactInspect dd1476 pool1476 bias1476 147 21151865 97 1 95 4 chartx1476w10 := by decide +kernel
theorem blockx1476w10 : Blocked dd1476 yy1476 4 97 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w10 blockx1476w11
def chartx1476w9 : Bins := [labels 7 0x400039005d001f001d0016000f,labels 5 0x4b0046003a001b0018]
theorem inspectx1476w9 : compactInspect dd1476 pool1476 bias1476 147 27576409 99 2 97 4 chartx1476w9 := by decide +kernel
theorem blockx1476w9 : Blocked dd1476 yy1476 4 99 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w9 blockx1476w10
def chartx1476w8 : Bins := [labels 13 0x4f004e004d0047004300420041003b0038005700350034001a,labels 7 0x4b00460040003f003d003a0039,labels 1 0x45]
theorem inspectx1476w8 : compactInspect dd1476 pool1476 bias1476 147 27329615 101 1 99 4 chartx1476w8 := by decide +kernel
theorem blockx1476w8 : Blocked dd1476 yy1476 4 101 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w8 blockx1476w9
def chartx1476w7 : Bins := [labels 11 0x46003f003c003a0038001b0019000e005b000a005a,labels 3 0x41001a0010]
theorem inspectx1476w7 : compactInspect dd1476 pool1476 bias1476 147 20099102 103 2 101 4 chartx1476w7 := by decide +kernel
theorem blockx1476w7 : Blocked dd1476 yy1476 4 103 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w7 blockx1476w8
def chartx1476w6 : Bins := [labels 13 0x4c003f003c002f002e002d002900280027000f000b000a0063,labels 9 0x530049003e003d002c002b002a00070006]
theorem inspectx1476w6 : compactInspect dd1476 pool1476 bias1476 147 206848058 105 2 103 4 chartx1476w6 := by decide +kernel
theorem blockx1476w6 : Blocked dd1476 yy1476 4 105 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w6 blockx1476w7
def chartx1476w5 : Bins := [labels 21 0x530049003e00620060005f0033003200310030002e002d002900270061006400090008006300070006,labels 21 0x5200510050004d004a00470041003d003b003700360035001b001a0018001700150014001300120011,labels 18 0x4c004800460045003f003c003a0038002f002800260025002400230019000f000b0005]
theorem inspectx1476w5 : compactInspect dd1476 pool1476 bias1476 147 202383414 113 1 105 4 chartx1476w5 := by decide +kernel
theorem blockx1476w5 : Blocked dd1476 yy1476 4 113 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w5 blockx1476w6
def chartx1476w4 : Bins := [labels 13 0x5200510050004d004a0041003b00620037003600350034005f,labels 9 0x5300490048006600440065003e00320030]
theorem inspectx1476w4 : compactInspect dd1476 pool1476 bias1476 147 203499559 116 2 113 4 chartx1476w4 := by decide +kernel
theorem blockx1476w4 : Blocked dd1476 yy1476 4 116 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w4 blockx1476w5
def chartx1476w3 : Bins := [labels 13 0x500041003e00620037002f002d002c002b002a002900220061,labels 8 0x4900650028000b000a006300070006,labels 1 0x53]
theorem inspectx1476w3 : compactInspect dd1476 pool1476 bias1476 147 140534074 118 1 116 4 chartx1476w3 := by decide +kernel
theorem blockx1476w3 : Blocked dd1476 yy1476 4 118 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w3 blockx1476w4
def chartx1476w2 : Bins := [labels 13 0x520050004c00490066004400650062002d0029002800210061,labels 8 0x3e003700350034005f00320030002a,labels 1 0x53]
theorem inspectx1476w2 : compactInspect dd1476 pool1476 bias1476 147 70337063 120 1 118 4 chartx1476w2 := by decide +kernel
theorem blockx1476w2 : Blocked dd1476 yy1476 4 120 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w2 blockx1476w3
def chartx1476w1 : Bins := [labels 15 0x5300500062002d002c002a002900270061001a0010000d000b000a0064,labels 12 0x52006f0041003e005d002b0021006b006a005b00010059,labels 6 0x4c0044003c002800150063]
theorem inspectx1476w1 : compactInspect dd1476 pool1476 bias1476 147 137379885 133 1 120 4 chartx1476w1 := by decide +kernel
theorem blockx1476w1 : Blocked dd1476 yy1476 4 133 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w1 blockx1476w2
def chartx1476w0 : Bins := [labels 15 0x530050004e004500660065004200620036003500340060002d00290061,labels 16 0x6f005e006c004100370057005f002f002b008200250022007f001d007d0056,labels 6 0x4c00490044006e003b0084]
theorem inspectx1476w0 : compactInspect dd1476 pool1476 bias1476 147 69230619 147 1 133 4 chartx1476w0 := by decide +kernel
theorem blockx1476w0 : Blocked dd1476 yy1476 4 147 := singleStep smallD1476 smallY1476 shaped1476 total1476 count1476 inspectx1476w0 blockx1476w1
theorem thin1476 : Thin dd1476 yy1476 4 := finalRows smallY1476 blockx1476w0
theorem limit1476 : Span.Limit 12 4 F5.h2 := Span.submitDirect iso1476 cover1476 thin1476
#print axioms limit1476
end Ribbon
