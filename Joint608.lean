import Simples
import FamilyLists
import ScreenGroup76
import ScreenGroup77
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd608 : Bucket := Quick.dd608
def yy608 : Bucket := Quick.yy608
theorem iso608 : Span.HOK 12 Fast.src608 dd608 [] := by decide +kernel
theorem smallD608 : Tall.Small dd608 := by
  have a : dd608.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY608 : Tall.Small yy608 := by
  have a : yy608.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan608 : Tall.Proof := (.done [2,2,2,1,2,8,8,1,8,2,1,4,2,8,8,8,4,4,4,4,4,4,4,4,4,2,4,2,4,4,4,2,2,2,2,2,1,1,1,2,2,2,2,1,2,2,2,8,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,1,1,3,1,2,2,1,2,2,2,2,2,2,1,1,2,2,1,2,2,8,8,1,4,4,4,4,4,4,4,4,8,4,4,1,1,2,2,4,2,4,4,4,4,4,4,4,1,2,4,4,2,4,4,4,4,4,4,1,1,2,1,4,4,4,4,4,4,4,4,2,2,1,1,1,1,1,1,8,1,1,1,2,1,8,8,1,1,8,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,1,1,2,2,2,2,1,2,1,1,8,1,3,2,2,1,8,1,8,8,1,1,8,8,2,2,1,1,1,1,1,1,1,2,1,1,1,1,8,1,8,2,2])
theorem col608 : Tall.check dd608 (yy608.take 211) 5 plan608 := by decide +kernel
theorem blockx608w0 : Blocked dd608 yy608 5 211 := terminal smallY608 (by decide +kernel) (Tall.checkSound smallD608 _ col608)
theorem thin608 : Thin dd608 yy608 5 := finalRows smallY608 blockx608w0
theorem limit608 : Span.Limit 12 5 Fast.src608 := Span.submitDirect iso608 Quick.cover608 thin608
#print axioms limit608
def dd609 : Bucket := Quick.dd609
def yy609 : Bucket := Quick.yy609
theorem iso609 : Span.HOK 12 Fast.src609 dd609 [] := by decide +kernel
theorem smallD609 : Tall.Small dd609 := by
  have a : dd609.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY609 : Tall.Small yy609 := by
  have a : yy609.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan609 : Tall.Proof := (.done [2,2,2,4,4,4,2,4,4,4,4,4,4,2,2,1,1,2,4,1,2,4,2,1,1,2,1,2,4,2,2,4,4,12,4,4,4,4,4,4,4,8,4,4,4,4,4,4,1,1,4,2,2,4,2,2,2,2,2,2,2,4,4,2,1,4,2,4,2,2,2,2,4,2,4,4,4,4,4,4,4,4,4,2,2,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,2,1,1,1,1,2,1,1,2,1,2,1,3,1,1,2,1,2,1,2,2,2,1,4,1,8,8,1,8,2,4,8,8,8,2,4,2,8,2,2,1,2,4,1,1,4,8,4,8,1,8,8,4,4,4,4,4,2,8,4,4,4,1,2,1,8])
theorem col609 : Tall.check dd609 (yy609.take 179) 5 plan609 := by decide +kernel
theorem blockx609w0 : Blocked dd609 yy609 5 179 := terminal smallY609 (by decide +kernel) (Tall.checkSound smallD609 _ col609)
theorem thin609 : Thin dd609 yy609 5 := finalRows smallY609 blockx609w0
theorem limit609 : Span.Limit 12 5 Fast.src609 := Span.submitDirect iso609 Quick.cover609 thin609
#print axioms limit609
def dd610 : Bucket := Quick.dd610
def yy610 : Bucket := [84977727,85737567,87056495,84117623,50792567,51609719,18065463,84125751,85108791,51587127,51617847,51954775,85738583,85639255,94019607,35808871,44181095,109192807,111158887,53634151,36856935,101868647,53503079,87057511,103834727,20096103,53650535,36873319,51553383,52601959,53519463,53617767,93463655,53658727,36881511,53527655,53642343,84125799,53633127,36937831,51617895,53649511,53657703,35808935,10659495,44181159,19056295,52577959,52585639,44213415,52602023,58893479,52610215,53634087,53650471,53658663,10643143,44197575,35808967,42100423,44066503,44181191,44189383,44196551,44197063,52602055,11167303,44197447,44590663,111683143,94004295,77227079,93873223,111699015,53650503,93987911,94003271,44197511,94004231,85100859,85107003,85108795,85631035,18235867,20078955,85614699,20103595,51938675,85722483,84117875,50792819,18579827,84640115,51609971,52003187,85623155,18587955,84648243,51618099,52011315,85631283,51955027,94019859,19564387,2859875,53658979,36881763,51955043,53003619,53527907,53232995,53642595,93980003,53633379,18588003,84648291,36938083,51618147,52011363,103391587,85631331,53649763,93987171,53657955,111683171,23643747,53650531,93987939,57721955,20104611,53659043,36881827,51561891,52610467,53527971,53626275,53642659,53633443,53649827,53658019,14853795,53634211,15901859,24290467,53650595,30581923,57713827,53658787,53658915,94019875,53659075,36881859,53528003,53642691,53633475,53649859,53658051,44197571,53650627,53659011,85738589,85746717,20210797,85222509,87057517,85746765,50800821,53634149,36938853,51618917,53650533,53658725,11167429,44197573,44590789,19580613,94004293,84609657,18589753,84650041,85633081,20206953,18769001,85615721,85746793,20104617,19580585,52004209,84642161,53658977,53659041,53659073,53518654,87073086,103850302,52707806,103839774,57724958,53502318,52740526,115374094,20219254,52725110,53511542,17271158,84117878,84248950,50792822,18317686,50823542,36929910,51609974,53641590,18319670,36938038,51618102,53649718,18662742,19711318,53265750,36488534,51168598,20235606,52741462,51955030,53003606,53527894,53232982,53249366,18334038,50839894,18596182,36946262,51626326,52019542,18792790,53657942,53264726,53265494,53265686,3397910,94019862,36927510,20088678,53610342,18269542,50775398,20104550,53658982,36881766,51561830,52610406,20235622,52741478,53527910,53626214,53642598,36921702,51601766,53633382,36938086,51618150,53649766,18334054,50839910,36946278,51626342,53657958,96603750,36857446,7521894,24299110,20104806,22201958,23250534,24168038,24266342,53626470,57689702,24282726,24298086,53634150,53650534,24298598,53658726,57721958,52610470,14853798,115353254,53658918,15902246,24299046,52610502,44197574,18793798,53658950,53265734,24299078,94004294,15883782,53649722,53625306,7526682,24287514,24301850,53633386,18272682,53658026,139891594,53249394,53265746,24282978,18793826,24298850,53658978,53265762,57722210,24299106,15894434,24283042,30574498,15901602,53659042,15902370,24283074,53659074,53479292,20219708,52971228,52020564,53265748,18335076,50840932,36947300,51627364,53658980,24299108,109279428,53659048,19056231,52577895,20079719,51536999,85091431,52585575,20104295,51561575,52610151,53625959,19056327,52577991,58869447,52585671,58877127,52610247,19580487,26895431,85615687,92955719,53634119,93480007,53658695,93996103,18531683,19580259,20104547,51561827,52610403,18761059,53626211,19580515,23250531,85615715,53634147,24298595,53658723,20104643,51561923,52610499,53626307,53634243,53658819,53658947,160318787,94004291]
theorem iso610 : Span.HOK 12 Fast.src610 dd610 [] := by decide +kernel
theorem smallD610 : Tall.Small dd610 := by
  have a : dd610.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY610 : Tall.Small yy610 := by
  have a : yy610.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan610 : Tall.Proof := (.done [4,2,2,8,2,4,4,8,4,4,4,4,2,2,8,1,1,1,2,6,2,2,2,2,2,4,6,2,8,8,4,2,8,6,2,4,2,8,2,2,8,2,2,1,1,1,1,1,2,1,1,1,1,2,2,2,1,3,1,1,2,1,1,1,2,1,1,1,2,2,10,2,2,2,2,8,2,1,2,4,4,4,4,4,1,8,4,8,8,4,4,4,4,4,8,4,4,4,4,8,4,4,4,1,1,12,8,4,4,4,1,4,8,2,8,8,4,8,8,8,8,4,8,4,2,1,4,8,8,1,5,1,1,1,4,1,1,8,4,4,1,1,1,1,1,1,1,1,4,8,9,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,8,2,8,8,4,4,2,2,2,1,2,4,4,4,4,16,8,8,8,4,1,8,4,4,4,8,4,4,4,16,16,16,1,1,2,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,8,24,16,8,1,8,16,16,16,8,16,4,4,4,2,4,4,4,2,16,16,16,4,4,16,1,1,1,1,8,10,2,8,2,1,1,8,2,8,2,2,2,8,8,8,4,8,2,4,2,1,1,1,9,1,1,1,1,1,1,1,1,1,2,2,1,2,8,1,1,1,2,1,1,1,1,4,2,16,1,2,2,4,4,4,4,4,1,4,4,1,4,8,1,4,1,16,1,1,1,1,1,1,1,1,1,1,1,16,4,2,16,16,4,1,16,4,8,1,2,4])
theorem col610 : Tall.check dd610 (yy610.take 339) 5 plan610 := by decide +kernel
theorem blockx610w1 : Blocked dd610 yy610 5 339 := terminal smallY610 (by decide +kernel) (Tall.checkSound smallD610 _ col610)
def pool610 : ℕ := 0x59a64434c722a18ccb150c665898633264c319922e18c8b170c6258b86132c5c3199623185cb118c664c8c651a64630b1633184ab198c6648ac611e456319162b18c4b158c2658ac612ac56308d62b19669111c665888e592644719932239629911ca34c88e19a644709563238c8b131c704c98e32264c71c123638c891b1c2458d8e332446719162338c4b119c26588ce322646728932338c49919c264c8ce322466709163338ccb16a0d06f188172c66419962b20c4f15904678ac8307c56408be2b20cb315506338aa832846dc09a439e0cc01df06658b8417287c207953510ccb16881e547441d287a20b943d103ca1e882e58cc4370c56219662b10ccb15882e58ac411ec5620b943b10cb315486590ae4856938a19960d5045b46a8664c2d4172d11a0b94c8d01cb646866483b4332a13a0792f03166991182e58c8c32cc54619962a3047b1518544cd8c322c5c60b9631303ca98986658a4c6e026a607153530c8b16986e188cc332c4660b962330cca9198664c8cc172c2660b943330dc119986648ccc17246660b86333058b19982a58ccc132c6660b9633301cb1998464cccc5c20e6619960b30c4f059846782cc307c16608be0b30cca859862742cc233a16619930b30c4d8598466c2cc332856619922b30cc315986498acc134c56619162b30c4b15984658acc332c56609962b30c1b159822d8acc332076609943b308cde058b35422c033d916196628b0cb3115865982ac332c15608f60ab0c67055862782ac233c15608de0ab0c1f055822f82ac32c855619622ab0cc315586518aac318c55619262ab04d315586198aac22cc55619662ab04b315582398aac332a136189d09b08ce84d822f126c3328176189c0bb08ce05d860f02ec117817618384bb141625d8a0712ec107897619842bb0c9215d82690aec6e0780e19260d70cc185b86e1a03c630781e19220ef18c284f8a61427c330a13e19962e08ccb16846658ac250b897118cc2b884ab1aa42658b5251c646928d3234847991a4268aad251aa839285d41c846ea0e4a1614f259a644509563628aa19b14544cd8a0aa66c519962328cca919462748ca233a46519932328c1ca2d4a38c89a530646d28a323684d191b4a38c83a51c445d19962c18cca930c544cd86332c1c319950e18cc9870c6650b86330c5c311962e18ccb170cb354246332c52319962518dc2928c3a54946332a4a30b9525183ca928c664c9460e2a6a319960d18cca868c664c34633285a319922d18cc3168c6458b46312c5a311962d18ccb168c2658b46370c4632cd12318cca918c2d18cc66a8266319960b19668858c66542c651aa163314d0b18c66858c62742c6233a163285d0b1846e858c664c2c659a056319942b18cb1158c6618ac6328c56318c62b188cb158c6658ac602ba36309543b1966a844c6318aa651aa13318cd0998c4e84cca17426611ba13328d40b98c6605cc62702e650b817308dc0b98c1c25cca0712e651c057318c42b984cb06aca34c0d6132616b08b20ed946a80eca255076512a13b289449d9669901c544cd0e59a60472cd12238cca911cd50c88e598644724d32239669911cd504c8e2a86647151332382a9991c645498e2a264c715131638a891b1c5444d8e2a066c7141336388899b1c544cd8e0a266c719962138cca909c664c84e322c4a71c152538c8a929c545494e32264a71912353848b1a9c5444d4e0a2a6a711133538ccb019c66540ce313a067119d0338cc9819ca0750ce3328467198623388cb119c66588ce592246719912338cc2919c64548ce312a46711952338cca919c26548ce630646729832338cc1919cc24c8ce232646719932339a80999cd044cce2a226671113333966a805ca3580ae51c445718c622b8c4e80dc626506e512a837281d41b844ea0dc62700ee3070877281c43b94c181bca3880be510a83f
def bias610 : ℕ := 0xfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped610 : pool610 = values yy610 := by decide +kernel
theorem total610 : bias610 = high yy610 := by decide +kernel
theorem count610 : 385=yy610.length := by decide +kernel
def chartx610w0 : Bins := [labels 14 0x15101410134012e00f200f000d500c800c700c500c400c20051003f,labels 24 0x14d0146012001090104010100e800dc00d200ae0092007c007700740068004900450044003c002700180012000a0009,labels 33 0x14701330132012f012c00f100d800d700d600c100c000bc00bb00b400b300b200b100a60095008a00660064006300620061006000520050004f0008000700060000,labels 2 0x130000e]
theorem inspectx610w0 : compactInspect dd610 pool610 bias610 385 16925763 385 1 339 5 chartx610w0 := by decide +kernel
theorem blockx610w0 : Blocked dd610 yy610 5 385 := singleStep smallD610 smallY610 shaped610 total610 count610 inspectx610w0 blockx610w1
theorem thin610 : Thin dd610 yy610 5 := finalRows smallY610 blockx610w0
def omit610 : Bucket := []
def perm610 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,339,340,341,19,20,342,343,21,344,22,23,24,25,26,27,28,29,30,31,32,345,33,34,346,347,35,348,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,349,62,350,351,63,64,352,353,65,354,66,67,68,69,355,356,70,71,357,358,359,360,72,73,74,75,361,362,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,363,364,365,105,106,366,367,107,108,109,368,369,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,370,371,125,372,373,126,127,374,375,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,376,150,151,377,378,152,379,153,154,155,156,157,380,158,381,382,383,384,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338]
theorem choice610 : Span.exactList Quick.yy610 omit610 yy610 perm610 := by decide +kernel
theorem limit610 : Span.Limit 12 5 Fast.src610 := by
  apply Span.submit iso610 Quick.cover610 smallY610 choice610 thin610
  simp [omit610]
#print axioms limit610
def dd611 : Bucket := Quick.dd611
def yy611 : Bucket := Quick.yy611
theorem iso611 : Span.HOK 12 Fast.src611 dd611 [] := by decide +kernel
theorem smallD611 : Tall.Small dd611 := by
  have a : dd611.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY611 : Tall.Small yy611 := by
  have a : yy611.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan611 : Tall.Proof := (.done [2,1,2,1,1,4,4,8,1,8,1,1,1,4,2,2,2,1,2,2,2,2,2,1,1,1,8,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,4,8,4,8,4,2,2,2,4,1,2,1,2,2,2,2,4,1,1,1,1,1,1,1,2,2,4,4,8,4,8,4,4,4,4,2,4,1,4,2,4,1,2,2,1,1,1,1,2,2,4,1,2,4,4,4,1,4,8,4,1,4,4,4,1,2,2,2,4,2,4,4,8,4,4,1,2,1,4,4,4,4,4,4,4,4])
theorem col611 : Tall.check dd611 (yy611.take 145) 5 plan611 := by decide +kernel
theorem blockx611w0 : Blocked dd611 yy611 5 145 := terminal smallY611 (by decide +kernel) (Tall.checkSound smallD611 _ col611)
theorem thin611 : Thin dd611 yy611 5 := finalRows smallY611 blockx611w0
theorem limit611 : Span.Limit 12 5 Fast.src611 := Span.submitDirect iso611 Quick.cover611 thin611
#print axioms limit611
def dd612 : Bucket := Quick.dd612
def yy612 : Bucket := Quick.yy612
theorem iso612 : Span.HOK 12 Fast.src612 dd612 [] := by decide +kernel
theorem smallD612 : Tall.Small dd612 := by
  have a : dd612.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY612 : Tall.Small yy612 := by
  have a : yy612.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan612 : Tall.Proof := (.done [8,16,1,16,16,2,16,16,16,16,8,8,16,16,8,2,16,1,4,4,4,4,1,1,1,1,16,4,4,4,8,8,8,8,8,8,16,8,16,8,8,8,4,16,1,1,1,1,1,1,1,16,4,8,1,8,1,8,4,1,16,16,16,8,1,1,1,1,1,1,1,1,8,1,1,2,1,1,1,1,16,1,1,1,1,1,1,1,1,1,16,3,1,1,1,1,1,1,16,1,1,4,16,1,8,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,3,2,1,1,1,1,2,2,2,2,1,2,2,2,4,4,16,16,1,1,2,8,16,8,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,8,2,2,2,2,8,4,4,4,16,4,4,4,4,1,1,2,2,2,8,1,2,1,1,1,4,4,4,8,2,8,1,8,1,1,4,4,1,1,2,4,2,16,2,4,16,1,1,8,4,2,1,1,1,1,2,2,2,1,1,1,2,2,1,2,1,1,4,4,2,2,2,2,4,1])
theorem col612 : Tall.check dd612 (yy612.take 239) 5 plan612 := by decide +kernel
theorem blockx612w0 : Blocked dd612 yy612 5 239 := terminal smallY612 (by decide +kernel) (Tall.checkSound smallD612 _ col612)
theorem thin612 : Thin dd612 yy612 5 := finalRows smallY612 blockx612w0
theorem limit612 : Span.Limit 12 5 Fast.src612 := Span.submitDirect iso612 Quick.cover612 thin612
#print axioms limit612
def dd613 : Bucket := Quick.dd613
def yy613 : Bucket := Quick.yy613
theorem iso613 : Span.HOK 12 Fast.src613 dd613 [] := by decide +kernel
theorem smallD613 : Tall.Small dd613 := by
  have a : dd613.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY613 : Tall.Small yy613 := by
  have a : yy613.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan613 : Tall.Proof := (.done [4,2,2,8,4,4,4,8,8,4,2,8,2,8,4,4,4,8,2,2,2,8,8,16,2,1,1,4,12,4,8,4,4,8,4,4,16,4,8,4,4,8,8,1,1,4,2,2,2,2,2,4,2,2,4,4,2,2,2,8,2,2,8,8,4,2,8,2,2,2,8,2,6,4,4,2,2,4,2,2,2,8,8,2,8,2,8,8,8,2,8,8,1,2,2,16,2,16,1,16,16,1,1,1,1,1,8,1,4,1,4,4,4,4,4,4,4,4,1,1,1,1,1,8,1,1,1,1,4,4,4,16,4,16,4,4,4,4,4,2,2,2,1,4,4,16,4,2,1,4,2,4,2,4,2,2,2,8,2,8,10,2,2,2,2,8,8,8,2,2,2,2,8,8,8,8,8,8,8,8,16,8,8,8,8,8,8,8,2,2,2,2,2,8,2,16,8,16,16,8,16,16,17,16,1,1,1,8,16,8,1,16,1,1,2,8,8,16,1,1,1,1,1,2,2,2,2,2,2,1,2,8,8,8,2,2,2,2,2,2,1,8,1,8,2,8,8,16,16,2,16,16,16,16,8,8,8,8,1,1,1,16,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,8,1,1,2,2,2,16,1,4,1,1,8,1])
theorem col613 : Tall.check dd613 (yy613.take 310) 5 plan613 := by decide +kernel
theorem blockx613w0 : Blocked dd613 yy613 5 310 := terminal smallY613 (by decide +kernel) (Tall.checkSound smallD613 _ col613)
theorem thin613 : Thin dd613 yy613 5 := finalRows smallY613 blockx613w0
theorem limit613 : Span.Limit 12 5 Fast.src613 := Span.submitDirect iso613 Quick.cover613 thin613
#print axioms limit613
def dd614 : Bucket := Quick.dd614
def yy614 : Bucket := Quick.yy614
theorem iso614 : Span.HOK 12 Fast.src614 dd614 [] := by decide +kernel
theorem smallD614 : Tall.Small dd614 := by
  have a : dd614.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY614 : Tall.Small yy614 := by
  have a : yy614.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan614 : Tall.Proof := (.done [2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,2,2,2,2,4,2,1,2,2,2,2,2,2,2,1,3,1,1,1,2,2,2,2,1,2,8,1,1,2,1,1,4,1,8,8,8,8,8,8,8,8,2,1,4,2,1,4,1,4,8,8,8,4,16,4,1,4,1,2,2,4,2,2,2,4,16,1,1,1,4,4,1,1,8,4,1,8,4,2,2,2,16,2,2,4,2,1,2,2,10,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,8,10,2,2,2,1,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,16,2,2,2,2,2,1,1,1,1,1,1,1,1,2,4,4,2,2,2,4,8,4,4,4,8,8,2,2,2,2,2,2,1,4,4,4,8,8,4,4,4,2,2,4,1,4,4,4,4,8,8,16,4,2,16,2,1,1,1,4,4,2,1])
theorem col614 : Tall.check dd614 (yy614.take 222) 5 plan614 := by decide +kernel
theorem blockx614w0 : Blocked dd614 yy614 5 222 := terminal smallY614 (by decide +kernel) (Tall.checkSound smallD614 _ col614)
theorem thin614 : Thin dd614 yy614 5 := finalRows smallY614 blockx614w0
theorem limit614 : Span.Limit 12 5 Fast.src614 := Span.submitDirect iso614 Quick.cover614 thin614
#print axioms limit614
def dd615 : Bucket := Quick.dd615
def yy615 : Bucket := Quick.yy615
theorem iso615 : Span.HOK 12 Fast.src615 dd615 [] := by decide +kernel
theorem smallD615 : Tall.Small dd615 := by
  have a : dd615.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY615 : Tall.Small yy615 := by
  have a : yy615.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan615 : Tall.Proof := (.done [2,2,2,1,1,2,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,3,1,1,1,2,2,2,2,2,1,2,1,2,2,2,3,1,2,1,2,1,1,1,8,1,1,1,2,2,8,1,1,3,1,1,1,2,2,2,2,2,1,2,1,2,1,2,2,1,2,2,2,1,9,1,8,8,8,1,1,1,1,1,1,1,1,2,2,2,2,8,1,1,8,2,1,1,1,8,1,1,1,1,2,1,1,4,1,1,1,1,1,1,2,1,4,4,1,2,1,1,1,1,1,1,1,1,8,1,1,8,4,4,4,8,1,4,2,2,4,2,2,2,2,2,2,4,4,4,8,4,1,2,4,4,2,2,8,8,2,1,2,1,2,4,1,2,1,1,1,1,4])
theorem col615 : Tall.check dd615 (yy615.take 182) 5 plan615 := by decide +kernel
theorem blockx615w0 : Blocked dd615 yy615 5 182 := terminal smallY615 (by decide +kernel) (Tall.checkSound smallD615 _ col615)
theorem thin615 : Thin dd615 yy615 5 := finalRows smallY615 blockx615w0
theorem limit615 : Span.Limit 12 5 Fast.src615 := Span.submitDirect iso615 Quick.cover615 thin615
#print axioms limit615
def dd616 : Bucket := Quick.dd616
def yy616 : Bucket := Quick.yy616
theorem iso616 : Span.HOK 12 Fast.src616 dd616 [] := by decide +kernel
theorem smallD616 : Tall.Small dd616 := by
  have a : dd616.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY616 : Tall.Small yy616 := by
  have a : yy616.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan616 : Tall.Proof := (.done [2,2,4,4,1,2,2,2,2,2,2,6,2,2,2,2,2,2,2,2,2,4,4,2,2,2,2,2,2,2,8,3,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,1,1,1,1,2,3,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,2,2,1,2,4,4,2,4,4,1,1,4,2,8,1,1,1,1,1,1,4,2,1,1,2,1,1,1,2,1,1,1,1,1,1,1,2,2,4,4,4,4,8,1,2,2,1,1,2,6,2,2,2,2,2,2,1,1,2,2,2,2,2,2,1,1,1,2,2,1,4,2,2])
theorem col616 : Tall.check dd616 (yy616.take 141) 5 plan616 := by decide +kernel
theorem blockx616w0 : Blocked dd616 yy616 5 141 := terminal smallY616 (by decide +kernel) (Tall.checkSound smallD616 _ col616)
theorem thin616 : Thin dd616 yy616 5 := finalRows smallY616 blockx616w0
theorem limit616 : Span.Limit 12 5 Fast.src616 := Span.submitDirect iso616 Quick.cover616 thin616
#print axioms limit616
def dd617 : Bucket := Quick.dd617
def yy617 : Bucket := Quick.yy617
theorem iso617 : Span.HOK 12 Fast.src617 dd617 [] := by decide +kernel
theorem smallD617 : Tall.Small dd617 := by
  have a : dd617.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY617 : Tall.Small yy617 := by
  have a : yy617.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan617 : Tall.Proof := (.done [1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,1,8,1,1,4,1,1,1,1,8,1,1,2,4,4,8,8,8,8,4,12,12,4,12,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,2,2,4,4,4,4,8,2,16,2,1,2,4,16,4,4,4,4,4,12,4,4,8,8,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,6,8,2,8,2,8,8,4,4,8,4,2,4,2,4,8,4,4,4,4,1,1,1,1,2,4,4,1,2,1,4,4,4,4,1,4,4,4,4,4,2,2,6,4,2,8,4,4,2,4,4,2,4,16,8,4,4,4,16,16,2,4,8,4,4,12,4,4,4,4,4,4,4,4,4,4,4,2,4,4,8,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,1,4,4,4,2,4,2,8,4,2,2,2,4,4,4,4,8,2,4,16,8,8,4,8,8,4,4,16,4,2,2,2,4])
theorem col617 : Tall.check dd617 (yy617.take 245) 5 plan617 := by decide +kernel
theorem blockx617w0 : Blocked dd617 yy617 5 245 := terminal smallY617 (by decide +kernel) (Tall.checkSound smallD617 _ col617)
theorem thin617 : Thin dd617 yy617 5 := finalRows smallY617 blockx617w0
theorem limit617 : Span.Limit 12 5 Fast.src617 := Span.submitDirect iso617 Quick.cover617 thin617
#print axioms limit617
def dd618 : Bucket := Quick.dd618
def yy618 : Bucket := Quick.yy618
theorem iso618 : Span.HOK 12 Fast.src618 dd618 [] := by decide +kernel
theorem smallD618 : Tall.Small dd618 := by
  have a : dd618.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY618 : Tall.Small yy618 := by
  have a : yy618.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan618 : Tall.Proof := (.done [1,1,1,2,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,4,8,4,4,4,4,4,4,4,4,8,1,4,2,2,2,2,2,2,2,2,1,2,1,2,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,2,1,2,2,4,2,2,8,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,2,2,2,8,2,2,2,2,4,4,4,8,4,4,4,2,8,10,8,2,2,2,2,2,2,2,2,4,4,4,4,4,8,2,8,8,2,4,2,2,2,2,4,4,2,8])
theorem col618 : Tall.check dd618 (yy618.take 182) 5 plan618 := by decide +kernel
theorem blockx618w0 : Blocked dd618 yy618 5 182 := terminal smallY618 (by decide +kernel) (Tall.checkSound smallD618 _ col618)
theorem thin618 : Thin dd618 yy618 5 := finalRows smallY618 blockx618w0
theorem limit618 : Span.Limit 12 5 Fast.src618 := Span.submitDirect iso618 Quick.cover618 thin618
#print axioms limit618
def dd619 : Bucket := Quick.dd619
def yy619 : Bucket := Quick.yy619
theorem iso619 : Span.HOK 12 Fast.src619 dd619 [] := by decide +kernel
theorem smallD619 : Tall.Small dd619 := by
  have a : dd619.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY619 : Tall.Small yy619 := by
  have a : yy619.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan619 : Tall.Proof := (.done [2,2,1,1,1,1,1,2,8,8,1,1,8,8,8,2,2,2,2,1,2,1,2,1,2,1,1,3,1,2,1,1,8,8,8,1,1,1,1,1,2,1,1,1,1,2,16,2,8,1,2,8,8,8,1,1,8,2,2,2,2,8,2,8,8,8,8,16,1,1,2,2,8,1,1,1,1,1,8,2,2,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,16,1,1,1,1,1,4,2,2,16,2,4,1,4,1,2,4,4,8,16,1,1,8,8,8,1,1,4,4,2,16,2,16,4,1,1,1,8,2,1,8,1,2,16,4,4,2,4,4,4,4,4,4,4,2,2,4,2,2,2,1,4,1,1,4])
theorem col619 : Tall.check dd619 (yy619.take 172) 5 plan619 := by decide +kernel
theorem blockx619w0 : Blocked dd619 yy619 5 172 := terminal smallY619 (by decide +kernel) (Tall.checkSound smallD619 _ col619)
theorem thin619 : Thin dd619 yy619 5 := finalRows smallY619 blockx619w0
theorem limit619 : Span.Limit 12 5 Fast.src619 := Span.submitDirect iso619 Quick.cover619 thin619
#print axioms limit619
end Ribbon
