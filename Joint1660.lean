import Simples
import FamilyLists
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1660 : Bucket := [135404181,69502362,135013733,71453290,42095779,19596380,25471059,39127212,77148976,149013440,251788288,268304384]
def yy1660 : Bucket := [50357151,50873247,54550943,55067039,50881183,55059103,55074975,53514351,5416719,34776847,37922575,51521295,51545871,2906895,17586959,36444943,51125007,52697871,36457231,51137295,53502735,51954447,24146191,22597903,40415759,7925775,56693047,56697399,52519575,103309975,107487895,107503767,24207639,53567767,56713495,89166183,91230567,91263079,40473127,106966791,105421575,107485959,91251975,7166215,21846279,23419143,7579143,36939271,40084999,107518471,51470747,156262811,156778907,156786843,170431083,171475563,171479147,51986891,22647115,37315211,51995275,53568139,152588043,169381643,170945291,171461387,156800267,4020491,18700555,20273419,6006283,35366411,38512139,171469323,59818301,59294269,101245597,105423517,63472285,105439389,29937949,63475997,63488285,84988269,87052653,87085165,61891117,61915693,101489421,101630733,85377805,13821197,30565645,30590221,88920333,11328013,44866061,44878349,155218334,155734430,63443358,155742366,169914990,170959470,170963054,62927310,28340558,46707342,63451790,63476366,170158862,153383694,154428174,13808910,30553358,30577934,154431758,11303438,44841486,44853774,172667406,210177264,52433775,52466287,60830414,155752203,172656395,156796683,51413871,53510767,52003531,55153191,56726055,37282319,45146669,103997965,84726541,88904461,155358990,172143374,172659470,170275598,155595534,53478255,53481839,61882733,50958955,52007243,55152971,50369391,51417455,54628711,61874798,61878606,61890894,85092109,101901069,103965453,19159823,52710159,154422027,54535071,55051167,22161167,54667023,22185743,54691599,56636175,55087887,90185479,88873735,87058183,103950087,91236103]
theorem iso1660 : Span.HOK 12 F5.h5 dd1660 [] := by decide +kernel
theorem smallD1660 : Tall.Small dd1660 := by
  have a : dd1660.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1660 : Tall.Small yy1660 := by
  have a : yy1660.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem gate1660x0k8 : Quick.rowSet dd1660 yy1660 0 8 := by decide +kernel
theorem gate1660x8k8 : Quick.rowSet dd1660 yy1660 8 8 := by decide +kernel
theorem gate1660x0k16 : Quick.rowSet dd1660 yy1660 0 16 := Quick.splitTest (a:=8) (b:=8) gate1660x0k8 gate1660x8k8
theorem gate1660x16k8 : Quick.rowSet dd1660 yy1660 16 8 := by decide +kernel
theorem gate1660x24k8 : Quick.rowSet dd1660 yy1660 24 8 := by decide +kernel
theorem gate1660x16k16 : Quick.rowSet dd1660 yy1660 16 16 := Quick.splitTest (a:=8) (b:=8) gate1660x16k8 gate1660x24k8
theorem gate1660x0k32 : Quick.rowSet dd1660 yy1660 0 32 := Quick.splitTest (a:=16) (b:=16) gate1660x0k16 gate1660x16k16
theorem gate1660x32k8 : Quick.rowSet dd1660 yy1660 32 8 := by decide +kernel
theorem gate1660x40k8 : Quick.rowSet dd1660 yy1660 40 8 := by decide +kernel
theorem gate1660x32k16 : Quick.rowSet dd1660 yy1660 32 16 := Quick.splitTest (a:=8) (b:=8) gate1660x32k8 gate1660x40k8
theorem gate1660x48k8 : Quick.rowSet dd1660 yy1660 48 8 := by decide +kernel
theorem gate1660x56k8 : Quick.rowSet dd1660 yy1660 56 8 := by decide +kernel
theorem gate1660x48k16 : Quick.rowSet dd1660 yy1660 48 16 := Quick.splitTest (a:=8) (b:=8) gate1660x48k8 gate1660x56k8
theorem gate1660x32k32 : Quick.rowSet dd1660 yy1660 32 32 := Quick.splitTest (a:=16) (b:=16) gate1660x32k16 gate1660x48k16
theorem gate1660x0k64 : Quick.rowSet dd1660 yy1660 0 64 := Quick.splitTest (a:=32) (b:=32) gate1660x0k32 gate1660x32k32
theorem cover1660 : Quick.Exhausts dd1660 yy1660 := Quick.rowSound gate1660x0k64
def plan1660 : Tall.Proof := (.done [2,2,2,2,4,2,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,1,8,4,4,4,2,8,8,1,2,1,4,4,4,4,2,8,8,8,1,1,1,4,8,8,8,8,1,1,1,8,2,8,8,8,8,1,8,8,2,8,8,8,1,1,1,8,2,4,4,4,4,4,2,2,2,2,2,2,4,2,4,4,2,2,2,2,2,4,4,4,8,8,4,8,1,1,1,2,2,4,4,4,8,2,2,2,2,2,2,4,4,4,4,1])
theorem col1660 : Tall.check dd1660 (yy1660.take 122) 4 plan1660 := by decide +kernel
theorem blockx1660w16 : Blocked dd1660 yy1660 4 122 := terminal smallY1660 (by decide +kernel) (Tall.checkSound smallD1660 _ col1660)
def pool1660 : ℕ := 0xae04e0e6322707298338395306c1cac03e0e348930f1b019878d0a1c3c2a50e1e342270f0a913878d200e7c680473e9344b0b192258784916c3cc64c61a612e30d28933868ec18538760629c3b0226e1a0c8b38c4245bc60126de349914b18cc8a58c2649ac76082da330116f19801b7a518cc3944c661ca4a930e5215987250a5c38a99261a50cd30d31971068ac388b4471c41e36192271a4c9138c660b2c66104de310836f4ac4385a92a1c2d2912e163a032ce19049378c804dbd90e19e0a4ab20e15635070ab0e838158f41c934710e0e94a870748d4381a56a1c934630e49239872891ac38791251c3c8328e164594706c1c538780639ca30b06e51851372882c9b9290e13c3c8119e4a428cf2501c678559941a2ac9a0d0566d06953344343a58a1a1d2650d0697286945b0c34c1d861a60c9b0d1d861168ec188b4a61a0da530516d28868b68f230474791223a1c8d11d324704e8f220a74c91453a608e29d1c4611e8e4304f5470d41624ba60b10dd305816e982c26ab21611d590b01eac85a562542d4709616a306b0b50c4785a4613c2c662c516319628b11cb1458566452c6328396a38906b51c4135a8a249ad2b0c136958419b4a830cd8c45866ccd1340e263a607119d30381ce981c2cab20e14d5907036ac8395c1941ccd0360e6489b07330178389a6489cae120ce57011672a848b38d85845c662c22e1716117334304b99a08a5cc50c52e32162971b0911b8d8444dc0f1e01e268b20f0ac688785c1c43c631861e330630f186258788b12c3c648361e30c1b0f1160d8784316c3c058b61e312870f1891387890a9c3c4254e1e052a70f19848378d21827c690453e308629f1a420cf8d01867c610873e300639f
def bias1660 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1660 : pool1660 = values yy1660 := by decide +kernel
theorem total1660 : bias1660 = high yy1660 := by decide +kernel
theorem count1660 : 174=yy1660.length := by decide +kernel
def chartx1660w15 : Bins := [labels 9 0x71004400420035003400330032002c002b,labels 9 0x79005b0030002f002e0027001f001e001d]
theorem inspectx1660w15 : compactInspect dd1660 pool1660 bias1660 174 52433486 125 2 122 4 chartx1660w15 := by decide +kernel
theorem blockx1660w15 : Blocked dd1660 yy1660 4 125 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w15 blockx1660w16
def chartx1660w14 : Bins := [labels 9 0x7900610060005f004f004c004b001f001d,labels 11 0x57005600550054002d0024002200210020001c001a]
theorem inspectx1660w14 : compactInspect dd1660 pool1660 bias1660 174 138970891 128 2 125 4 chartx1660w14 := by decide +kernel
theorem blockx1660w14 : Blocked dd1660 yy1660 4 128 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w14 blockx1660w15
def chartx1660w13 : Bins := [labels 9 0x7400720065006400630062005c005b0043,labels 9 0x610060005f00590058004f004d004c002b,labels 1 0x79]
theorem inspectx1660w13 : compactInspect dd1660 pool1660 bias1660 174 51413579 131 1 128 4 chartx1660w13 := by decide +kernel
theorem blockx1660w13 : Blocked dd1660 yy1660 4 131 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w13 blockx1660w14
def chartx1660w12 : Bins := [labels 7 0x79007700720071006500630062,labels 6 0x740070006e006a005c005b]
theorem inspectx1660w12 : compactInspect dd1660 pool1660 bias1660 174 54628903 133 2 131 4 chartx1660w12 := by decide +kernel
theorem blockx1660w12 : Blocked dd1660 yy1660 4 133 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w12 blockx1660w13
def chartx1660w11 : Bins := [labels 14 0x79006500630062004500440043003500340033002d002c002b001a,labels 6 0x5e00500042007e007d003a]
theorem inspectx1660w11 : compactInspect dd1660 pool1660 bias1660 174 36758029 136 2 133 4 chartx1660w11 := by decide +kernel
theorem blockx1660w11 : Blocked dd1660 yy1660 4 136 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w11 blockx1660w12
def chartx1660w10 : Bins := [labels 7 0x79004800470046003800370033,labels 7 0x68006700490040003d003b0032]
theorem inspectx1660w10 : compactInspect dd1660 pool1660 bias1660 174 84710157 138 2 136 4 chartx1660w10 := by decide +kernel
theorem blockx1660w10 : Blocked dd1660 yy1660 4 138 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w10 blockx1660w11
def chartx1660w9 : Bins := [labels 7 0x790061002d002c002b001f001d,labels 12 0x570056008600550054004c002a002200210020001c001a,labels 3 0x4b00250024]
theorem inspectx1660w9 : compactInspect dd1660 pool1660 bias1660 174 138580750 141 1 138 4 chartx1660w9 := by decide +kernel
theorem blockx1660w9 : Blocked dd1660 yy1660 4 141 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w9 blockx1660w10
def chartx1660w8 : Bins := [labels 18 0x57005600860055005400530051004b004a0038002500240023001b001a001900070006,labels 11 0x520050004f004e004d004c0035001f001e001d001c]
theorem inspectx1660w8 : compactInspect dd1660 pool1660 bias1660 174 134624014 143 2 141 4 chartx1660w8 := by decide +kernel
theorem blockx1660w8 : Blocked dd1660 yy1660 4 143 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w8 blockx1660w9
def chartx1660w7 : Bins := [labels 9 0x7900480046003500340033001f001e001d,labels 7 0x42007f007e007d003e00310030,labels 1 0x44]
theorem inspectx1660w7 : compactInspect dd1660 pool1660 bias1660 174 53477741 146 1 143 4 chartx1660w7 := by decide +kernel
theorem blockx1660w7 : Blocked dd1660 yy1660 4 146 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w7 blockx1660w8
def chartx1660w6 : Bins := [labels 7 0x790062005c005b004f004d004c,labels 11 0x770075007400720070006f006e0087005900560086,labels 3 0x8e0061005f]
theorem inspectx1660w6 : compactInspect dd1660 pool1660 bias1660 174 50958411 149 1 146 4 chartx1660w6 := by decide +kernel
theorem blockx1660w6 : Blocked dd1660 yy1660 4 149 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w6 blockx1660w7
def chartx1660w5 : Bins := [labels 9 0x7900770075006500630062004f004d004c,labels 7 0x740070008e006f006e00870061,labels 1 0x72]
theorem inspectx1660w5 : compactInspect dd1660 pool1660 bias1660 174 50368871 152 1 149 4 chartx1660w5 := by decide +kernel
theorem blockx1660w5 : Blocked dd1660 yy1660 4 152 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w5 blockx1660w6
def chartx1660w4 : Bins := [labels 7 0x790034002c002b001f001e001d,labels 13 0x48004600440042007f007e007d003100290028002700830026,labels 3 0x3e0030002e]
theorem inspectx1660w4 : compactInspect dd1660 pool1660 bias1660 174 61874254 155 1 152 4 chartx1660w4 := by decide +kernel
theorem blockx1660w4 : Blocked dd1660 yy1660 4 155 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w4 blockx1660w5
def chartx1660w3 : Bins := [labels 7 0x79007600450044004300380036,labels 14 0x6d006c006b00660065006400630042007d00940093003a00390092,labels 3 0x7c00350034]
theorem inspectx1660w3 : compactInspect dd1660 pool1660 bias1660 174 68313869 158 1 155 4 chartx1660w3 := by decide +kernel
theorem blockx1660w3 : Blocked dd1660 yy1660 4 158 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w3 blockx1660w4
def chartx1660w2 : Bins := [labels 9 0x79005c005b004f004d0030002f002e001e,labels 7 0x53005200510050004e004a0026,labels 1 0x5d]
theorem inspectx1660w2 : compactInspect dd1660 pool1660 bias1660 174 19155723 161 1 158 4 chartx1660w2 := by decide +kernel
theorem blockx1660w2 : Blocked dd1660 yy1660 4 161 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w2 blockx1660w3
def chartx1660w1 : Bins := [labels 13 0x790076007500730071007c00470043003f003800370036001f,labels 17 0x77008d006e009a0099006800980066006500630062004f004900410040003b0019,labels 9 0x7400720070006f006a0069006700640055]
theorem inspectx1660w1 : compactInspect dd1660 pool1660 bias1660 174 20972295 171 1 161 4 chartx1660w1 := by decide +kernel
theorem blockx1660w1 : Blocked dd1660 yy1660 4 171 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w1 blockx1660w2
def chartx1660w0 : Bins := [labels 7 0x79007700760075004400380036,labels 14 0x78008c006d006c006b007c00650064006300940093003a00920034,labels 3 0x6800660039]
theorem inspectx1660w0 : compactInspect dd1660 pool1660 bias1660 174 70264583 174 1 171 4 chartx1660w0 := by decide +kernel
theorem blockx1660w0 : Blocked dd1660 yy1660 4 174 := singleStep smallD1660 smallY1660 shaped1660 total1660 count1660 inspectx1660w0 blockx1660w1
theorem thin1660 : Thin dd1660 yy1660 4 := finalRows smallY1660 blockx1660w0
theorem limit1660 : Span.Limit 12 4 F5.h5 := Span.submitDirect iso1660 cover1660 thin1660
#print axioms limit1660
end Ribbon
