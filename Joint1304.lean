import Simples
import FamilyLists
import ScreenGroup163
import ScreenGroup164
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1304 : Bucket := Quick.dd1304
def yy1304 : Bucket := Quick.yy1304
theorem iso1304 : Span.HOK 12 Fast.src1304 dd1304 [] := by decide +kernel
theorem smallD1304 : Tall.Small dd1304 := by
  have a : dd1304.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1304 : Tall.Small yy1304 := by
  have a : yy1304.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1304 : Tall.Proof := (.done [2,1,1,1,1,1,4,8,2,2,2,2,2,1,1,1,1,1,2,2,1,1,1,5,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,4,1,1,1,1,1,16,1,2,2,2,2,8,8,8,8,8,8,8,4,2,2,4,4,2,1,1,1,1,2,2,1,2,2,16,8,2,4,8,8,8,1,2,2,4,8,16,16,2,4,2,16,2,2,8,2,8,2,8,4,2,4,4,2,4,4,2,2,16,4,4,8,4,2,2,4,4,4,8,16,4,16,1,1,4,4,4,4,1,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,16,4,4,4,1,8,4,4,4,1,9,1,1,1,1,3,1,1,1,1,8,9,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,8,2,2,2,1,1,1,1,1,1,2,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,8,8,16,1,16,1,1,1,16,16,16,16,16,2,2,16,2,16,1,2,1,8,8,8,8,8,1,8,8,1,8,8,1,1,8,1,1,1,1,8,16,16,16,2,16,8,16,16,4])
theorem col1304 : Tall.check dd1304 (yy1304.take 295) 5 plan1304 := by decide +kernel
theorem blockx1304w0 : Blocked dd1304 yy1304 5 295 := terminal smallY1304 (by decide +kernel) (Tall.checkSound smallD1304 _ col1304)
theorem thin1304 : Thin dd1304 yy1304 5 := finalRows smallY1304 blockx1304w0
theorem limit1304 : Span.Limit 12 5 Fast.src1304 := Span.submitDirect iso1304 Quick.cover1304 thin1304
#print axioms limit1304
def dd1305 : Bucket := Quick.dd1305
def yy1305 : Bucket := Quick.yy1305
theorem iso1305 : Span.HOK 12 Fast.src1305 dd1305 [] := by decide +kernel
theorem smallD1305 : Tall.Small dd1305 := by
  have a : dd1305.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1305 : Tall.Small yy1305 := by
  have a : yy1305.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1305 : Tall.Proof := (.done [2,1,2,2,16,8,4,4,2,1,3,2,2,1,1,1,3,2,1,8,8,8,1,1,2,1,1,1,1,1,1,3,2,1,2,1,1,1,1,1,1,2,3,4,1,2,1,1,2,4,4,4,8,8,2,8,2,8,2,1,1,2,2,1,8,1,4,4,4,4,4,2,1,1,8,2,1,8,2,2,2,1,2,1,1,1,1,1,1,1,1,1,4,8,4,12,4,4,4,4,2,4,4,1,4,4,4,4,12,4,4,4,4,2,2,4,4,2,2,4,1,2,4,2,2,1,4,4,4,4,2,2,1,4,4,4,8,2,4,2,2,2,4,4,4,4,4,4,4,4,4,4,4,1,4,1,4,2,4,4,2,2,2,2,2,1,4,4,4,4,2,2,2,6,6,2,6,2,2,2,2,2,4,2,2,4,2,2,2,2,2,2,2,4,4,4,2,2,2,2,2,4,2,4,2,4,2,2,2,2,2,2,1,2,1,1,1,2,1,1,16,8,2,2,1,2,2,4,1,1,2,2,2,4,4,8,2,2,1,1,2,6,4,2,4,2,2,4,2,4,4,4,2,2,4,2,2,2,4,4,2,1,1,1,1,1,1,2,2,2,2,4,16,4,8,2,8,8,2,4,2,8,1,8,8,8,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,8,4,6,2,2,2,4,4,4,8,6,2,2,2,2,2,2,8,4,12,4,4,4,4,4,4,4,4,4,16,4,4,12,4,4,4,4,4,8,4,4,8,8,2,2,2,4,4,8,2,2,4,4,8,2,2,4,4,16,2,2,4,4,2,2,4,4])
theorem col1305 : Tall.check dd1305 (yy1305.take 368) 5 plan1305 := by decide +kernel
theorem blockx1305w0 : Blocked dd1305 yy1305 5 368 := terminal smallY1305 (by decide +kernel) (Tall.checkSound smallD1305 _ col1305)
theorem thin1305 : Thin dd1305 yy1305 5 := finalRows smallY1305 blockx1305w0
theorem limit1305 : Span.Limit 12 5 Fast.src1305 := Span.submitDirect iso1305 Quick.cover1305 thin1305
#print axioms limit1305
def dd1306 : Bucket := Quick.dd1306
def yy1306 : Bucket := Quick.yy1306
theorem iso1306 : Span.HOK 12 Fast.src1306 dd1306 [] := by decide +kernel
theorem smallD1306 : Tall.Small dd1306 := by
  have a : dd1306.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1306 : Tall.Small yy1306 := by
  have a : yy1306.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1306 : Tall.Proof := (.done [4,2,4,1,2,16,1,4,2,2,4,4,4,4,4,4,4,4,4,4,8,8,1,4,1,8,1,8,4,8,8,8,4,8,2,8,16,4,8,8,8,4,2,4,4,2,4,2,8,2,1,1,1,1,3,2,8,1,1,1,1,1,1,1,2,2,1,3,1,1,1,1,1,1,1,2,2,1,1,8,1,2,1,1,1,8,2,8,1,1,1,1,2,2,2,8,8,8,1,1,1,2,1,2,1,2,2,2,2,2,8,2,2,1,1,1,1,1,8,4,4,8,4,4,8,2,2,1,8,1,8,2,8,2,2,1,8,1,8,1,2,1,1,2,2,2,4,4,4,2,1,1,1,1,1,2,2,1,1,8,1,1,8,1,1,1,1,2,1,1,1,8,1,1,4,2,4,4,2,2,2,2,2,2,1,1,2,1,2,1,1,2,1,1,8,1,2,2,2,1,2,2,4,2,2,2,1,1,1,2,1,1,1])
theorem col1306 : Tall.check dd1306 (yy1306.take 213) 5 plan1306 := by decide +kernel
theorem blockx1306w0 : Blocked dd1306 yy1306 5 213 := terminal smallY1306 (by decide +kernel) (Tall.checkSound smallD1306 _ col1306)
theorem thin1306 : Thin dd1306 yy1306 5 := finalRows smallY1306 blockx1306w0
theorem limit1306 : Span.Limit 12 5 Fast.src1306 := Span.submitDirect iso1306 Quick.cover1306 thin1306
#print axioms limit1306
def dd1307 : Bucket := Quick.dd1307
def yy1307 : Bucket := [136729231,136794255,206056551,202454119,140059751,202723431,170075015,136794759,209867659,159470987,159601035,159732875,209796363,210058251,137040115,151720179,204017907,86642931,153751795,204083443,17508723,2832499,137050227,134953075,136525939,69810291,204028019,136919155,201930867,203503731,69875827,204093555,136984691,201996403,203569267,203962483,137042035,151722099,204019827,86644851,153753715,204085363,137046131,151726195,204023923,86648947,153757811,204089459,137048179,204025971,204091507,155354035,151726387,137050163,204027955,204093491,201929939,3092691,137310419,135213267,136786131,137048275,137179347,202191059,204026067,137244883,202256595,204091603,137302227,137306323,201931859,3094611,135215187,136788051,137050195,202192979,204027987,137246803,202258515,204093523,137304147,137308243,137310291,137310355,170076947,137312275,137302243,201931875,159994979,3094627,135215203,136788067,137050211,202192995,204028003,137246819,202258531,204093539,137304163,160110691,137308259,160122979,2060387,137310307,160125027,137312291,202192067,137310403,25913667,143473731,202193987,210058307,107522101,136778453,136747605,9660229,151725465,160105881,143338777,160113945,160114969,159602057,160122249,160126089,137050225,204028017,204093553,160110705,160109777,137310417,143342673,137312337,160126049,137312353,153360622,153491662,170011534,151407502,153488270,153504398,74464358,204487782,206584934,2566618,17246682,19278298,203500762,136784090,151464154,153495770,17262938,136719258,151407514,153488282,17263002,136784282,151464346,153495962,151472538,153504410,84285930,153491690,85354602,2440650,67452362,69287370,10821066,75832778,77667786,92607946,2570698,92608970,94509514,136658122,201669834,203504842,210050250,136788170,10829130,75840842,77675850,92629322,210058314,136658314,201670026,203505034,210050442,159733130,136788362,210058506,137042162,151722226,204019954,86644978,153753842,204085490,137050226,204028018,204093554,138582962,506322,2570706,3090898,69811410,204029138,136920274,201931986,203504850,203963602,204020946,204025042,204027090,3094738,135215314,136788178,137050322,202193106,204028114,137246930,202258642,204093650,137304274,137308370,137310418,2603346,204029010,134716306,138779538,138845074,136780690,1010578,3091346,137309074,135211922,136784786,137046930,137178002,137243538,135220114,151473042,151735186,137300882,137307026,136788370,137308562,137304722,3107474,137308818,137317010,137319058,204029074,137312402,136813330,137308946,204020962,137304290,140065890,204029026,138845090,202194114,204029122,137309058,160123778,19270620,136981212,137235164,153488092,153750236,153757916,2780764,137251420,153504348,153766492,151407516,153488284,137251484,153504412,153766556,9596748,11677516,3829324,11169356,11693644,4083276,171453044,3829332,2764760,11145176,27920344,3025880,27921368,2829784,11210200,3090904,137243352,137047256,204025048,204090584,137308376,9072472,11153240,9137496,11218264,25912664,25913688,11169368,11234392,137243544,160058264,137047448,143347096,160122264,137308568,160123288,204086504,204094568,3026888,68593608,4073416,2571720,3091912,3095752,137313480,135216328,136789192,137051336,137182408,202194120,204029128,137247944,202259656,204094664,137305288,137309384,137311432,137312456,1994568,4075336,2059592,4091464,137313352,136789384,137309576,137313416,10690512,2830288,11210704,1812432,1027024,3091408,2073552,11214544,135240400,143366864,143497936,137304784,137308880,137051344,204029136,204094672,137312464,1797968,9138000,9662288,11218768,2059088,2075472,3124048,4107088,2083664,11234896,11261520,137337424,137309072,160123792,3092416,2074560,137313472,2060096,137312339,137181267,137312355,137181283,137312323,137312466,137181394,137312338,137312354,137182402,137312450]
theorem iso1307 : Span.HOK 12 Fast.src1307 dd1307 [] := by decide +kernel
theorem smallD1307 : Tall.Small dd1307 := by
  have a : dd1307.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1307 : Tall.Small yy1307 := by
  have a : yy1307.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1307 : Tall.Proof := (.done [4,4,1,16,1,16,16,4,4,2,4,4,1,1,1,1,1,1,16,1,1,1,5,1,1,1,17,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,16,16,1,1,1,16,4,5,4,1,1,1,1,16,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,8,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,2,1,1,1,1,4,8,2,2,2,2,2,2,2,2,16,1,1,1,1,2,1,2,1,2,1,1,1,8,4,4,8,1,1,1,4,4,4,1,4,4,4,2,4,4,4,4,4,4,4,4,8,1,4,1,4,1,1,4,4,4,4,4,4,4,4,1,1,4,4,4,1,1,2,1,4,4,4,4,2,4,4,1,4,1,1,1,1,1,1,1,1,4,4,4,1,9,8,1,1,1,16,1,16,4,4,4,8,1,1,4,1,1,4,4,4,8,1,4,4,4,4,2,4,6,2,2,8,2,2,2,2,2,4,2,4,4,4,4,4,4,4,1,4,4,2,1,4,1,1,4,1,1,2,2,8,8,8,8,8,8,8,8,2,2,8,8,8,8,2,2,2,8,8,8,8,8,8,8,2,2,8,2,2,2,8,8,2,1,8,8,2,2,2,2,2,2,8,8,2,2,2,2,2,8,2,1,1,8,8,8,2,2,2,6,2,2,2,4,1,1,4,4,4,2,2,2,4,2,8,2,8,2,2,2,2,2,2,2,2,8,8,8,8,4,4,4,4,8,8,1,1,8,2,2,2,8,8,8,8,8,8,8,2,8,2,2,2,8,8,2])
theorem col1307 : Tall.check dd1307 (yy1307.take 379) 5 plan1307 := by decide +kernel
theorem blockx1307w1 : Blocked dd1307 yy1307 5 379 := terminal smallY1307 (by decide +kernel) (Tall.checkSound smallD1307 _ col1307)
def pool1307 : ℕ := 0x105e718482d3cc24179c3120bce14905a71a482f38d24179c21a0b4e18d05e70c682d38534179c29807dbd0105e798001fa7c001797e0262d2e4105e572082f9a50055eb2802adb94003f96a003eab50017d5a8007ead4003ed6a00ab2f50049b7a8022dbd40036dea082f38d06151e6830a4f34105679a082f2ad04178d6822366b4111735a080f9ad00558f68007e8f4005e57a000fabd000dd3e802ac3f400565fa00a31fd04179e4420bcb62104e7b1082f3c4801f3724007db52007c5e9001e6f484179c6420bcd32105e599082f1cc86151e643038f32105c7990c293cc86069e6420b4f32105679908273cc84079e6420bcf32005e799002f2dc80139ee400f89f2082d4f9002e2fc86151e3430a873a1316933082f29984c5a2cc222d36610565b3098a4b9841715cc02adb160154dcb018b69580c5b2ac02acb560116dab00aa2f5804537ac20bca36185459b0c292cd8415966c20b8ab6005e53b00ab0dd801596ec06a82f6005c57b01aa07d805507ec00a8bf60074dca8a382a7401f272602c9b930154dc9803a6e4c05917a60249bd3125495389264a9c417254e24982e7120c973892a4a5c493252e20b92970054dcb892a28dc495056e24982b7105c15b882a2adc09305ee262d2e0905e5704c293cc26069e61211a6e8985278c48593c624178c7130a4738905e56248279b124179c4930a4f24905ea52482f4a92417954900bdaa4905e352482f29924139cc920bc8e4905e172490b4b92483a5c9203d2e4905c572482d2b9241595c9209cae4901e572482f2b9201795c9003dae4904e37248469b92422cdc9201e6e4985278a4027b952417986920bca34905e31a4c2a38d26071c6920b8e34985271a4c0d38d24159c69209ce34901e71a402f38d26149a6930a4b34985239a4c283cd26109e693024f34905279a4c293cd22149e6900bca74804e73a4007b9d24214dd930a8e1c985270e482b38726150c7924a863c8a5431e4c2918f24858c7920ac63c990a7a14827398a4c2aac5321476298427b14c053d8a4129ec53214f128b0ad2944a13d4a2429ea50294f52904e7194c851cca6109e653014f32904a79945a219ca2c28ce5009ce728b0a2b944a11dca2428ee5029477288427b944053dca0129ee51459a1a924c31d450619ea493254d241d266924c5334907299a41394cd041da66924c17349064b9a41315cd041da56924c51b490728da413946d3084b36824c53b410729da01394ed3140f19986078cc4703c66493254724982e3920c971ca222b8e4930c67249063b905e70c298b54614179c28a22cf14505e61a298b14d14c58c38b0a8e1c585270e282b38714c5aa44a62d1625306ab1298b29194c5928ca22cb4653160b3290b2599049b3a2a09a695504e25aa668a8356429e21b034f10d11a788618b69434179861b034d30d05e704698b50634179831807dc18d31690c682f28634c58c31a0bc618d85470c6c0e38634171c31b0a4e18d81a70c682b38634139c31a03ce18c05e70c698954636049e31a0bc438d05e7026a232b134179849a0bcc14d05e50a682f18536151c29b038e14d05c70a6c2938536069c29a0ace14d04e70a680f38530179c29b024f14d05e41a682f10d36151869b038c34d05c61a6c2930d36069869a0b4c34d05661a682730d34079869a0bcc34c05e61a6c0934d36151c19b0a4e0cd056706690b29334a141d9b0a8c1cd85260e682b30736151439a4a8a1cca5450e6c2928734859439a0aca1cd85430e692a18732950c39b0a461cd21630e682b18736141c39b088e1cd81470e682a38736151c3990a8e1cd84270e6c0938734149c39b0a4e1cc85270e682338734059c39a0ace1cc05670e610b29736150879a4a843cca5421e6c2910f34858879a0ac43cd90a7816c813d0b4c2aa45a60d462d302ab16c82538b413a943a88c8e1d82aa0ce85924676089a33b120b19d04ea11e826528f
def bias1307 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffcfffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1307 : pool1307 = values yy1307 := by decide +kernel
theorem total1307 : bias1307 = high yy1307 := by decide +kernel
theorem count1307 : 390=yy1307.length := by decide +kernel
def chartx1307w0 : Bins := [labels 8 0x13d012b0122011f0107007300700033,labels 11 0x16b0134012001160111009800890079000a00090008]
theorem inspectx1307w0 : compactInspect dd1307 pool1307 bias1307 390 137181250 390 2 379 5 chartx1307w0 := by decide +kernel
theorem blockx1307w0 : Blocked dd1307 yy1307 5 390 := singleStep smallD1307 smallY1307 shaped1307 total1307 count1307 inspectx1307w0 blockx1307w1
theorem thin1307 : Thin dd1307 yy1307 5 := finalRows smallY1307 blockx1307w0
def omit1307 : Bucket := []
def perm1307 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,379,72,73,74,380,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,381,90,91,92,382,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,383,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,384,213,214,215,385,216,217,218,219,220,221,222,223,224,225,386,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,387,258,388,259,260,389,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378]
theorem choice1307 : Span.exactList Quick.yy1307 omit1307 yy1307 perm1307 := by decide +kernel
theorem limit1307 : Span.Limit 12 5 Fast.src1307 := by
  apply Span.submit iso1307 Quick.cover1307 smallY1307 choice1307 thin1307
  simp [omit1307]
#print axioms limit1307
def dd1308 : Bucket := Quick.dd1308
def yy1308 : Bucket := Quick.yy1308
theorem iso1308 : Span.HOK 12 Fast.src1308 dd1308 [] := by decide +kernel
theorem smallD1308 : Tall.Small dd1308 := by
  have a : dd1308.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1308 : Tall.Small yy1308 := by
  have a : yy1308.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1308 : Tall.Proof := (.done [4,2,2,4,4,4,4,8,4,4,4,4,2,8,8,2,1,2,2,2,1,1,2,1,2,2,2,2,2,2,2,1,1,2,1,2,2,2,2,2,2,4,1,1,3,1,2,1,1,1,1,1,1,1,2,2,2,1,3,1,1,2,2,1,1,2,2,2,1,2,2,1,1,1,1,1,1,2,2,1,2,2,2,2,1,1,2,2,2,2,1,1,4,4,4,4,4,4,4,4,4,4,1,4,4,8,4,1,4,12,4,4,4,4,4,4,4,4,4,1,4,12,4,12,4,4,4,4,4,4,12,16,4,4,4,4,4,4,4,4,4,4,4,4,16,8,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,8,8,4,4,4,4,4,8,8,8,4,4,4,16,16,4,4,8,8,1,1,1,1,1,1,2,1,1,2,1,2,1,4,2,4,4,4,8,1,2,1,1,1,1,1,1,1,2,16,8,2,1,3,1,16,1,1,2,1,1,16,16,2,16,16,16,16,1,16,1,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,16,4,1,1,1,1,8,1,4,8,4,4,4,8,2,2,2,2,1,1,2,1,8,2,2,2,1,16,2,4,4,4,4,4,16,4,4,16,4,8,8,1,1,1,1,8,4,8,8,8,4,16,4,4,4,8,4,4,4,4,8,8,4,4,4,8,2,2,2,2,3,2,8,8,1,8,8,2,1,1,1,1,1,1,16,8,4,16,1,8,1,1])
theorem col1308 : Tall.check dd1308 (yy1308.take 354) 5 plan1308 := by decide +kernel
theorem blockx1308w0 : Blocked dd1308 yy1308 5 354 := terminal smallY1308 (by decide +kernel) (Tall.checkSound smallD1308 _ col1308)
theorem thin1308 : Thin dd1308 yy1308 5 := finalRows smallY1308 blockx1308w0
theorem limit1308 : Span.Limit 12 5 Fast.src1308 := Span.submitDirect iso1308 Quick.cover1308 thin1308
#print axioms limit1308
def dd1309 : Bucket := Quick.dd1309
def yy1309 : Bucket := Quick.yy1309
theorem iso1309 : Span.HOK 12 Fast.src1309 dd1309 [] := by decide +kernel
theorem smallD1309 : Tall.Small dd1309 := by
  have a : dd1309.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1309 : Tall.Small yy1309 := by
  have a : yy1309.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1309 : Tall.Proof := (.done [2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,4,1,2,1,3,2,1,1,1,8,1,1,1,2,1,8,1,2,1,1,2,2,8,1,1,4,2,2,4,2,2,4,2,2,4,2,2,2,1,1,1,1,1,1,1,1,4,2,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,2,2,1,2,8,1,1,4,4,4,1,4,4,8,1,1,1,1,1,1,4,2,1,1,1,1,2,1,1,1,1,4,1,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,1,4,1,1])
theorem col1309 : Tall.check dd1309 (yy1309.take 156) 5 plan1309 := by decide +kernel
theorem blockx1309w0 : Blocked dd1309 yy1309 5 156 := terminal smallY1309 (by decide +kernel) (Tall.checkSound smallD1309 _ col1309)
theorem thin1309 : Thin dd1309 yy1309 5 := finalRows smallY1309 blockx1309w0
theorem limit1309 : Span.Limit 12 5 Fast.src1309 := Span.submitDirect iso1309 Quick.cover1309 thin1309
#print axioms limit1309
def dd1310 : Bucket := Quick.dd1310
def yy1310 : Bucket := Quick.yy1310
theorem iso1310 : Span.HOK 12 Fast.src1310 dd1310 [] := by decide +kernel
theorem smallD1310 : Tall.Small dd1310 := by
  have a : dd1310.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1310 : Tall.Small yy1310 := by
  have a : yy1310.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1310 : Tall.Proof := (.done [1,4,4,4,16,4,4,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,4,1,1,2,2,2,1,2,2,2,1,3,1,1,1,1,1,1,2,2,2,1,1,2,2,1,2,2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,16,16,16,2,4,4,1,1,1,1,1,8,4,8,4,4,2,2,1,4,4,4,8,4,8,4,4,2,16,2,4,4,4,2,4,4,2,4,8,16,16,4,4,4,4,4,4,16,4,4,1,4,16,1,8,4,4,4,8,8,4,4,1,1,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,1,8,2,4,2,1,2,8,8,2,2,2,2,4,1,4,2,2,2,2,2,1,4,4,8,4,2,1,2,1,1,4,4,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,4,1,8,4,1,16,4,1,1,2,1,1,8,4,16,16,4,4,4,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,2,1,2,1,2,1,1,2,2,2,8,4,1,1,1,4,1,4,4,1,16,1,1,4,4,4,1,8,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1])
theorem col1310 : Tall.check dd1310 (yy1310.take 405) 5 plan1310 := by decide +kernel
theorem blockx1310w0 : Blocked dd1310 yy1310 5 405 := terminal smallY1310 (by decide +kernel) (Tall.checkSound smallD1310 _ col1310)
theorem thin1310 : Thin dd1310 yy1310 5 := finalRows smallY1310 blockx1310w0
theorem limit1310 : Span.Limit 12 5 Fast.src1310 := Span.submitDirect iso1310 Quick.cover1310 thin1310
#print axioms limit1310
def dd1311 : Bucket := Quick.dd1311
def yy1311 : Bucket := Quick.yy1311
theorem iso1311 : Span.HOK 12 Fast.src1311 dd1311 [] := by decide +kernel
theorem smallD1311 : Tall.Small dd1311 := by
  have a : dd1311.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1311 : Tall.Small yy1311 := by
  have a : yy1311.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1311 : Tall.Proof := (.done [1,1,1,1,3,3,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,1,2,2,2,2,1,3,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,4,1,1,2,2,4,2,4,2,2,1,1,1,4,8,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,2,1,4,1,1,1,4,1,4,4,4,4,4,4,2,8,4,6,4,4,8,4,4,4,4,4,4,2,2,8,8,8,2,1,4,4,4,4,4,4,2,2,2,1,1,1,1,1,1,1,1,4,1,1,1,2,2,4,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,2,2,2,4,2,4,2,2,2,2,2,2,2,4,2,2,2,2,2,2,2,1,2,1,1,1,1,1,1,1,1,1,4,1,2,2,1,4,1,1,2,2,1,2,1,1,2,2,1,2])
theorem col1311 : Tall.check dd1311 (yy1311.take 245) 5 plan1311 := by decide +kernel
theorem blockx1311w0 : Blocked dd1311 yy1311 5 245 := terminal smallY1311 (by decide +kernel) (Tall.checkSound smallD1311 _ col1311)
theorem thin1311 : Thin dd1311 yy1311 5 := finalRows smallY1311 blockx1311w0
theorem limit1311 : Span.Limit 12 5 Fast.src1311 := Span.submitDirect iso1311 Quick.cover1311 thin1311
#print axioms limit1311
def dd1312 : Bucket := Quick.dd1312
def yy1312 : Bucket := Quick.yy1312
theorem iso1312 : Span.HOK 12 Fast.src1312 dd1312 [] := by decide +kernel
theorem smallD1312 : Tall.Small dd1312 := by
  have a : dd1312.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1312 : Tall.Small yy1312 := by
  have a : yy1312.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1312 : Tall.Proof := (.done [4,4,4,4,1,16,8,1,1,1,1,16,16,16,1,1,1,1,1,1,1,2,1,16,2,1,1,2,1,1,1,1,1,1,1,1,1,8,2,1,1,1,2,1,1,4,1,2,1,1,2,1,1,1,16,4,16,1,1,4,4,4,4,2,1,1,2,2,4,2,2,1,3,2,1,2,1,16,2,1,2,2,4,1,1,16,16,1,1,1,1,3,1,2,1,1,3,1,1,2,2,1,1,1,1,2,1,2,2,2,1,16,1,1,3,2,3,1,1,1,2,1,1,3,1,1,1,1,1,1,16,1,1,1,1,1,2,1,16,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,4,4,4,1,2,4,2,2,1,4,1,1,1,1,1,1,16,2,1,1,2,2,4,4,16,1,1,1,1,4,4,16,16,4,4,2,2,16,1,1,16,1,1,4,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,8,2,8,8,8,2,8,8,8,8,1,8,2,2,2,1,2,8,8,8,8,8,8,8,8,4,4,8,8,8,4,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,1,8,8,8,8,8,8,8,8,2,8,2,2,2,2,2,2,2,8,2,8,1,1,2,8,16,8])
theorem col1312 : Tall.check dd1312 (yy1312.take 298) 5 plan1312 := by decide +kernel
theorem blockx1312w0 : Blocked dd1312 yy1312 5 298 := terminal smallY1312 (by decide +kernel) (Tall.checkSound smallD1312 _ col1312)
theorem thin1312 : Thin dd1312 yy1312 5 := finalRows smallY1312 blockx1312w0
theorem limit1312 : Span.Limit 12 5 Fast.src1312 := Span.submitDirect iso1312 Quick.cover1312 thin1312
#print axioms limit1312
def dd1313 : Bucket := Quick.dd1313
def yy1313 : Bucket := Quick.yy1313
theorem iso1313 : Span.HOK 12 Fast.src1313 dd1313 [] := by decide +kernel
theorem smallD1313 : Tall.Small dd1313 := by
  have a : dd1313.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1313 : Tall.Small yy1313 := by
  have a : yy1313.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1313 : Tall.Proof := (.done [1,4,4,5,1,1,4,5,1,1,1,4,4,1,4,1,1,1,16,4,20,4,4,4,4,4,4,5,1,1,1,1,4,4,4,4,4,4,4,4,4,1,1,2,1,1,1,1,1,1,2,1,4,4,4,1,4,1,1,2,1,1,17,1,1,1,2,1,16,1,1,1,4,1,1,1,8,1,1,4,16,1,1,2,2,10,3,2,2,2,3,1,2,16,1,1,2,2,2,2,2,2,2,2,2,3,1,2,1,1,16,1,1,2,2,2,10,2,2,2,2,2,8,8,2,2,16,1,1,16,1,1,8,2,1,1,1,2,1,8,1,1,2,1,16,4,16,4,1,4,4,4,4,4,4,4,4,2,1,4,16,4,2,2,1,1,1,2,2,2,2,10,2,2,2,2,8,8,1,2,2,4,12,8,4,4,4,1,4,4,1,4,4,4,4,4,1,2,2,8,2,8,2,2,2,8,2,2,2,2,2,16,8,2,2,2,2,2,2,16,8,4,4,8,2,2,2,2,2,2,4,8,4,4,4,2,4,4,2,4,2,4,4,4,4,4,1,1,8,1,9,1,1,1,8,1,1,16,8,8,1,1,8,8,8,2,3,1,1,1,1,1,8,8,2,16,16,4,1,8,1,8,24,8,8,8,8,8,8,8,8,8,8,8,16,16,16,8,16,2,16,8,2,2,1,3,1,1,1,16,1,8,2,4,4,16,4,16,4,16,8,4,8,4,20,4,4,4,16,16,16,16,4,8,8,8,2,2,16,4,16,4,8,8,2,8,2,16,8,4,8,4,4,8,8,4,8,4,4,8,8,4,2,2,16,4,4,4,4,4,2,8,8,1,8,16,8,4,8,4,8,8,8,8,2,8,2,2,2,2,4,8,4,2,8,4,2,2,8,8,8,2,2,2,2,8,16,2,16,4,20,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,4,4,1,1,1,4,4,4,4,4,1,1,1,1,1,1,1,4,1,1,1,1,1,2,3,2,16,1,2,1,1,1,2,2,16,1,2,16,1,2,1,2,1,1,1,16,1,16,1,1,2,2,1,2,2,16,4,4,16,2,4,4,4,4,4,8,4,4,4,1,4,1,16,8,2,16,2,4,1,16,16,16,2,16,1,2,4,16,4])
theorem col1313 : Tall.check dd1313 (yy1313.take 515) 5 plan1313 := by decide +kernel
theorem blockx1313w0 : Blocked dd1313 yy1313 5 515 := terminal smallY1313 (by decide +kernel) (Tall.checkSound smallD1313 _ col1313)
theorem thin1313 : Thin dd1313 yy1313 5 := finalRows smallY1313 blockx1313w0
theorem limit1313 : Span.Limit 12 5 Fast.src1313 := Span.submitDirect iso1313 Quick.cover1313 thin1313
#print axioms limit1313
def dd1314 : Bucket := Quick.dd1314
def yy1314 : Bucket := Quick.yy1314
theorem iso1314 : Span.HOK 12 Fast.src1314 dd1314 [] := by decide +kernel
theorem smallD1314 : Tall.Small dd1314 := by
  have a : dd1314.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1314 : Tall.Small yy1314 := by
  have a : yy1314.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1314 : Tall.Proof := (.done [1,2,1,2,2,2,1,4,1,1,16,16,2,2,10,2,8,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,1,3,2,1,1,1,2,2,2,1,2,2,2,2,8,1,9,1,1,1,1,8,1,1,2,1,1,1,1,1,8,1,3,16,1,1,1,2,2,16,1,1,1,1,2,2,1,2,2,1,2,2,1,1,16,2,1,1,4,2,1,2,2,1,2,1,2,2,2,2,1,2,1,2,2,1,1,1,1,4,1,16,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,1,4,2,2,2,4,2,2,2,1,2,1,1,1,1,2,1,2,2,2,2,2,4,1,8,4,4,4,8,8,24,8,8,8,8,8,8,8,8,8,8,8,1,8,1,1,1,1,8,8,8,1,1,1,8,1,1,8,4,1,1,1,1,1,1,1,1,4,4,4,4,1,4,1,8,1,1,8,4,4,8,4,4,4,4,2,16,1,1,16,4,4,16,1,8,8,8,16,4,4,16,4,4,16,8,16,4,16,4,4,4,1,1,8,1,2,8,8,8,4,4,4,4,4])
theorem col1314 : Tall.check dd1314 (yy1314.take 263) 5 plan1314 := by decide +kernel
theorem blockx1314w0 : Blocked dd1314 yy1314 5 263 := terminal smallY1314 (by decide +kernel) (Tall.checkSound smallD1314 _ col1314)
theorem thin1314 : Thin dd1314 yy1314 5 := finalRows smallY1314 blockx1314w0
theorem limit1314 : Span.Limit 12 5 Fast.src1314 := Span.submitDirect iso1314 Quick.cover1314 thin1314
#print axioms limit1314
def dd1315 : Bucket := Quick.dd1315
def yy1315 : Bucket := Quick.yy1315
theorem iso1315 : Span.HOK 12 Fast.src1315 dd1315 [] := by decide +kernel
theorem smallD1315 : Tall.Small dd1315 := by
  have a : dd1315.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1315 : Tall.Small yy1315 := by
  have a : yy1315.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1315 : Tall.Proof := (.done [2,2,1,2,1,1,1,1,1,1,1,2,1,1,2,1,2,2,2,1,1,2,1,2,8,8,2,4,2,4,1,2,2,2,1,1,1,3,1,2,1,1,1,3,1,1,2,1,1,2,2,2,1,1,8,1,1,2,1,8,2,1,1,2,2,2,2,2,1,1,1,1,3,1,1,1,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,2,2,1,8,8,1,1,8,1,1,8,8,4,4,2,1,1,1,1,1,1,4,4,4,4,4,1,4,4,4,4,4,8,4,4,2,1,8,4,2,4,4,2,2,2,8,4,2,2,4,4,2,2,2,4,4,4,1,8,4,1,2,1,8,4,1,4,2,1,1,2,4,1,1,1,1])
theorem col1315 : Tall.check dd1315 (yy1315.take 178) 5 plan1315 := by decide +kernel
theorem blockx1315w0 : Blocked dd1315 yy1315 5 178 := terminal smallY1315 (by decide +kernel) (Tall.checkSound smallD1315 _ col1315)
theorem thin1315 : Thin dd1315 yy1315 5 := finalRows smallY1315 blockx1315w0
theorem limit1315 : Span.Limit 12 5 Fast.src1315 := Span.submitDirect iso1315 Quick.cover1315 thin1315
#print axioms limit1315
end Ribbon
