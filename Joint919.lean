import Simples
import FamilyLists
import ScreenGroup114
import ScreenGroup115
import ScreenGroup116
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd919 : Bucket := Quick.dd919
def yy919 : Bucket := Quick.yy919
theorem iso919 : Span.HOK 12 Fast.src919 dd919 [] := by decide +kernel
theorem smallD919 : Tall.Small dd919 := by
  have a : dd919.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY919 : Tall.Small yy919 := by
  have a : yy919.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan919 : Tall.Proof := (.done [1,4,4,16,16,8,4,16,16,8,16,16,16,1,16,2,1,2,1,16,16,16,2,10,2,2,2,2,2,8,2,2,8,2,2,4,2,16,2,3,1,16,1,1,1,1,16,1,1,2,3,1,1,1,16,8,1,2,1,1,2,4,1,4,1,16,1,1,16,8,8,1,1,1,1,1,1,4,1,8,1,1,1,1,1,1,1,1,1,1,1,4,16,16,1,1,1,1,1,1,1,1,1,1,1,16,1,16,1,2,1,1,1,1,1,1,8,3,1,16,1,16,2,1,1,1,2,1,1,1,4,2,2,2,2,16,1,8,8,16,2,3,1,2,1,2,2,1,1,2,2,2,1,2,2,2,2,1,2,2,2,1,1,3,2,2,1,2,1,1,1,1,1,1,3,1,1,2,2,2,2,2,1,1,1,8,1,1,1,1,1,1,1,2,2,2,2,2,4,1,1,1,4,1,1,1,4,4,4,4,1,1,8,1,1,3,1,1,1,2,1,1,1,1,1,1,1,1,2,1,2,2,2,16,16,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,8,8,4,1,2,2,2,2,8,4,16,16,16,8,2,2,2,2,2,8,4,16,16,8,16,2,2,2,1,2,1,2,16,1,1,16,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,8,1,2,2])
theorem col919 : Tall.check dd919 (yy919.take 308) 5 plan919 := by decide +kernel
theorem blockx919w0 : Blocked dd919 yy919 5 308 := terminal smallY919 (by decide +kernel) (Tall.checkSound smallD919 _ col919)
theorem thin919 : Thin dd919 yy919 5 := finalRows smallY919 blockx919w0
theorem limit919 : Span.Limit 12 5 Fast.src919 := Span.submitDirect iso919 Quick.cover919 thin919
#print axioms limit919
def dd920 : Bucket := Quick.dd920
def yy920 : Bucket := Quick.yy920
theorem iso920 : Span.HOK 12 Fast.src920 dd920 [] := by decide +kernel
theorem smallD920 : Tall.Small dd920 := by
  have a : dd920.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY920 : Tall.Small yy920 := by
  have a : yy920.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan920 : Tall.Proof := (.done [1,1,2,1,1,1,1,1,2,2,2,2,2,4,4,4,4,2,2,2,2,2,2,2,4,4,2,4,2,4,4,4,4,1,1,1,1,1,1,8,4,1,8,2,2,2,2,2,4,4,1,1,8,8,4,1,2,4,2,2,1,1,1,1,4,1,1,4,2,2,2,2,2,4,8,2,4,4,4,8,2,8,1,8,4,4,4,2,1,2,2,4,8,8,2,8,1,4,1,1,1,1,8,2,2,2,4,8,2])
theorem col920 : Tall.check dd920 (yy920.take 109) 5 plan920 := by decide +kernel
theorem blockx920w0 : Blocked dd920 yy920 5 109 := terminal smallY920 (by decide +kernel) (Tall.checkSound smallD920 _ col920)
theorem thin920 : Thin dd920 yy920 5 := finalRows smallY920 blockx920w0
theorem limit920 : Span.Limit 12 5 Fast.src920 := Span.submitDirect iso920 Quick.cover920 thin920
#print axioms limit920
def dd921 : Bucket := Quick.dd921
def yy921 : Bucket := Quick.yy921
theorem iso921 : Span.HOK 12 Fast.src921 dd921 [] := by decide +kernel
theorem smallD921 : Tall.Small dd921 := by
  have a : dd921.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY921 : Tall.Small yy921 := by
  have a : yy921.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan921 : Tall.Proof := (.done [8,8,1,2,2,1,3,1,2,1,1,1,1,1,1,2,2,3,2,2,2,1,1,2,1,16,2,1,1,1,1,2,8,2,2,2,2,1,2,4,8,8,4,4,2,4,4,4,16,2,2,16,2,2,2,2,16,2,16,4,4,4,4,4,1,1,1,8,1,8,16,16,1,8,16,1,1,8,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,4,1,8,1,1,8,4,2,2,2,1,4,8,4,1,4,4,4,4,4,4,4,4,4,8,16,4,4,4,1,4,2,2,4,4,4,4,4,4,1,4,2,4,1,4,8,8,2,1,2,1,8,8,8,8,8,8,2,4,8,4,4,8,8,8,8,8,1,8,1,1,8,1])
theorem col921 : Tall.check dd921 (yy921.take 169) 5 plan921 := by decide +kernel
theorem blockx921w0 : Blocked dd921 yy921 5 169 := terminal smallY921 (by decide +kernel) (Tall.checkSound smallD921 _ col921)
theorem thin921 : Thin dd921 yy921 5 := finalRows smallY921 blockx921w0
theorem limit921 : Span.Limit 12 5 Fast.src921 := Span.submitDirect iso921 Quick.cover921 thin921
#print axioms limit921
def dd922 : Bucket := Quick.dd922
def yy922 : Bucket := Quick.yy922
theorem iso922 : Span.HOK 12 Fast.src922 dd922 [] := by decide +kernel
theorem smallD922 : Tall.Small dd922 := by
  have a : dd922.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY922 : Tall.Small yy922 := by
  have a : yy922.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan922 : Tall.Proof := (.done [4,2,2,8,2,8,2,8,8,8,2,1,1,1,1,8,8,1,1,2,8,2,2,1,8,8,8,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,2,1,2,16,3,1,1,1,2,1,3,2,1,1,1,2,8,2,2,2,1,1,3,2,1,1,1,2,1,2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,8,2,1,1,8,2,2,1,1,1,1,1,1,1,1,8,8,1,1,1,1,2,2,2,2,1,8,1,2,2,2,2,1,4,4,4,1,4,2,2,8,2,4,2,2,1,4,4,4,2,2,2,1,4,2,1,8,2,2,8,2,2,2,8,8,8,8,8,8,8,1,2,2,16,2,2,8,2,2,2,8,2,2,4,4,4,8,4,4,4,4,8,2,8,8,8,8,8,2,2,16,8,8,2,8,16,2,2,2,2,2,1,1,2,1,1,1,1,1,1,1,1,1,8,2,2,2,2,1,1,1,2,2,2,2,2,2,4,1,1,1,2,1,1,1,1,1,1,1,1,8,8,1,2,4,2,4,1,2,2,2,2,10,2,2,2,16,2,8,2,2,1,1,1,8,2,2,8,4,4,4,4,1,1,2,2,8,16,8,1,8,8])
theorem col922 : Tall.check dd922 (yy922.take 278) 5 plan922 := by decide +kernel
theorem blockx922w0 : Blocked dd922 yy922 5 278 := terminal smallY922 (by decide +kernel) (Tall.checkSound smallD922 _ col922)
theorem thin922 : Thin dd922 yy922 5 := finalRows smallY922 blockx922w0
theorem limit922 : Span.Limit 12 5 Fast.src922 := Span.submitDirect iso922 Quick.cover922 thin922
#print axioms limit922
def dd923 : Bucket := Quick.dd923
def yy923 : Bucket := Quick.yy923
theorem iso923 : Span.HOK 12 Fast.src923 dd923 [] := by decide +kernel
theorem smallD923 : Tall.Small dd923 := by
  have a : dd923.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY923 : Tall.Small yy923 := by
  have a : yy923.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan923 : Tall.Proof := (.done [2,2,2,2,2,2,2,2,2,4,2,2,2,2,1,2,4,1,2,2,2,1,1,1,1,2,1,1,1,2,2,4,2,2,2,2,4,4,1,4,1,2,1,2,1])
theorem col923 : Tall.check dd923 (yy923.take 45) 5 plan923 := by decide +kernel
theorem blockx923w0 : Blocked dd923 yy923 5 45 := terminal smallY923 (by decide +kernel) (Tall.checkSound smallD923 _ col923)
theorem thin923 : Thin dd923 yy923 5 := finalRows smallY923 blockx923w0
theorem limit923 : Span.Limit 12 5 Fast.src923 := Span.submitDirect iso923 Quick.cover923 thin923
#print axioms limit923
def dd924 : Bucket := Quick.dd924
def yy924 : Bucket := Quick.yy924
theorem iso924 : Span.HOK 12 Fast.src924 dd924 [] := by decide +kernel
theorem smallD924 : Tall.Small dd924 := by
  have a : dd924.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY924 : Tall.Small yy924 := by
  have a : yy924.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan924 : Tall.Proof := (.done [8,16,8,1,1,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,16,8,1,1,1,1,1,1,1,1,1,1,1,1,16,2,8,1,1,1,1,4,2,2,6,4,2,4,4,4,4,4,4,2,16,2,1,4,1,1,2,16,2,2,8,2,2,2,2,4,2,4,2,4,1,16,4,16,2,1,1,1,1,1,1,1,1,1,8,1,4,2,2,1,1,2,2,2,2,3,1,1,1,2,1,1,1,1,2,1,2,2,2,2,2,2,2,16,1,1,1,1,8,1,2,8,8,4,4,8,8,4,4,4,8,16,8,1,8,4,4,1,1,1,1,1,1,2,3,1,1,1,1,1,2,1,1,2,8,1,1,8,1,1,4,16,2,1,1,8,2,2,4,4,2,2,2,4,2,4,16,4,2,2,2,2,2,2,4,2,4,2,2,2,1,2,1])
theorem col924 : Tall.check dd924 (yy924.take 197) 5 plan924 := by decide +kernel
theorem blockx924w0 : Blocked dd924 yy924 5 197 := terminal smallY924 (by decide +kernel) (Tall.checkSound smallD924 _ col924)
theorem thin924 : Thin dd924 yy924 5 := finalRows smallY924 blockx924w0
theorem limit924 : Span.Limit 12 5 Fast.src924 := Span.submitDirect iso924 Quick.cover924 thin924
#print axioms limit924
def dd925 : Bucket := Quick.dd925
def yy925 : Bucket := [168834351,168957231,43140399,177358127,143803695,168969519,176309551,177227055,177341743,177357103,168973359,177357871,177358095,143807063,177357399,177360983,143934887,202655143,209995175,177345831,109462823,177358119,109494567,177361959,109495335,176436551,13026887,169357675,169415019,176783723,168965419,13845803,139674923,143869227,202589483,209929515,206652715,177292587,113329451,177358123,139543499,46221131,177292107,176756067,202720675,205866435,43074477,177292205,143737773,168903597,176243629,177226669,177275821,177291693,177291949,43061037,43075373,143756077,177277741,177292077,135482669,142822701,43076909,177294637,143740205,168906029,176246061,43142445,177360173,143805741,168971565,176311597,177229101,143854893,177278253,177343789,170931501,143869229,177292589,177358125,135502125,1820973,9161005,9685293,35244333,42584365,43108653,35309869,42649901,43174189,143870253,169429293,176769325,177293613,177359149,143886637,169445677,176785709,177309997,177375533,43109421,43174957,139676717,177294381,177359917,143887405,177310765,177376301,139678765,139679789,11649933,177292173,177294605,177360141,168889205,139598453,139659893,34686901,101795253,101795509,135498549,35212597,169430325,135875893,168381749,168906037,169364789,169413941,169428277,1820981,67881269,68405557,35244341,101304629,101828917,35309877,101370165,101894453,202590517,169429301,202606901,169445685,204640565,202607157,35245109,169430069,169446453,51929557,51986901,177277781,177292117,176246101,176768341,177293653,177363029,11618197,43075477,45107093,11649941,11650709,70370965,77710997,91293333,143887125,169430293,176770325,177294613,143727461,135629669,143756133,143952741,177277797,143759717,177281381,177310053,13834853,139663973,143858277,143886949,143890533,43075493,177292197,202720677,177292709,204801445,143858469,143887141,143871269,169430309,176770341,177294629,177360165,143890725,68667685,101566757,109496613,13850149,68666917,13883461,204817797,168889321,46206825,139533161,143756137,177277801,177310057,177277865,177292201,177293737,13847849,139676969,143871273,177294633,177360169,169430321,177294753,168974398,63604766,9850158,42356014,43142446,177360174,143805742,168971566,176311598,143936814,176442670,177229102,177343790,170931502,177358126,42387758,177359150,42388526,177359918,177360142,177363030,78041238,86429846,94556310,177360166,109496614,135604714,169423210,1534378,68635050,143870378,202590634,209930666,202721706,68642986,1535274,4681002,5467434,139668778,13847850,139676970,143871274,177294634,177360170,109496618,13855114,13856010,68643026,1535394,143871394,13856130,3771196,137988924,135891772,136940348,137464636,137923388,137956156,169413436,171445052,169427772,137986876,168906044,137533756,1820988,35244348,35309884,169429308,137988412,169445692,171477308,137988668,11649948,137988892,177294620,7450140,177292204,4033324,137726764,137988908,137702700,143871276,177294636,177360172,4041004,3517996,4041260,51971060,4001588,4033332,137726772,137988916,169430324,68667700,101566772,204835124,4034100,204835380,51995092,4025620,4042260,4042276,156767096,137988920,8042776,9653549,143871277,9686061,13847597,143871021,143871245,13880333]
theorem iso925 : Span.HOK 12 Fast.src925 dd925 [] := by decide +kernel
theorem smallD925 : Tall.Small dd925 := by
  have a : dd925.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY925 : Tall.Small yy925 := by
  have a : yy925.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan925 : Tall.Proof := (.done [8,8,2,6,2,2,2,16,4,2,8,4,2,2,2,8,4,4,4,4,4,4,16,4,4,8,4,8,8,8,8,8,8,16,16,16,16,16,4,16,4,8,8,8,16,4,8,24,16,8,8,8,8,16,8,1,8,1,1,8,1,1,1,17,1,1,16,1,17,16,1,16,1,1,1,1,8,1,16,16,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,16,1,1,8,2,1,8,1,16,1,8,1,1,8,4,1,2,3,1,1,1,1,1,8,2,2,2,2,2,2,2,2,2,1,1,1,1,2,1,16,1,1,4,4,1,4,4,4,1,8,4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1,8,1,1,1,8,1,1,1,1,8,8,4,16,4,1,1,1,1,16,16,16,1,1,1,2,2,1,2,4,8,16,8,1,8,8,8,8,16,16,8,16,16,16,1,16,2,2,2,2,1,3,2,1,2,4,16,1,1,8,2,2,2,16,1,2,2,2,2,2,2,2,1,8,2,2,2,2,2,1,2,16,16,16,16,8,8,16,16,16,16,2,8,4,16,2,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,8,1,1])
theorem col925 : Tall.check dd925 (yy925.take 321) 5 plan925 := by decide +kernel
theorem blockx925w1 : Blocked dd925 yy925 5 321 := terminal smallY925 (by decide +kernel) (Tall.checkSound smallD925 _ col925)
def pool925 : ℕ := 0x69e606a24d3435126985a0d34c2d049e616a24d34b41269a5a07ab91841cc59c25604de007b5c4803dae1401eb68a0c65875186b146803d8e3461ac49a183724d082f9268a194d3441cc59a20d62cd007b166803d0f3418c81fa00f6a8b006b5c5803da92c54926962a4534b11269a588352d2c41cc59620d62cb007b1658a9143ac038d70e2a45347107316380b1c39c41cc51e28e224f14331278839893c50ca49e086b24f0433927801bc93c4194c9e284534f10730678a19433c51c059e28642cf107216788388b3c418c59e20a62cf103316788398b3c01cc59e034db6091269b440176da220bb469034db4281a6d314686c92a54926952a4534a91269a548534d2a069a695214cb4a80a6da540476d2a00bb695105da2a982a9354c8349aa609a4d5224d26a882e935401769aa50c98b52054a7a8d0d924ca924d262d1684b149b425894da12ca92585654926872a4930b850d985ca92492e14364972a4914b94606a5ca920d2e54826972a1134b91289a5ca824d2e5092697224934b95249a5c2924d2e1432697025934b8795103ca12583e548a6d0a86534c55249a52a914d29449a694a14d34a41a69a52a9149a9548a1d4aa442ea552312d2a910b69448c5b4a1446da45821ed2a110be961aa2c2834f611482f8c4a0d3562534364929837249482f924a89399255492692aa4534955129a4aa194d25449a692a24e2c95126364ac3505a5548a2d2b0551695522874a29147a5449cc32a24e299512634ca8531a650698d32aa46259552232ca891996554885b2a2522d9512316ca8158b654488db2aa4534555129a2aa194d15449c58a95c41a549438d2a431c695058e34a82c70e545608f2a2914795058a3caaa49615552292aaa894555540a6aaaa450d5552216aa31941d518c30eaa86630d5432986a219cc35609c51ab0ca44d5433126ac13893550ca49ab04d24d4c25926a60ac93510d649a984724d4c13926a219c935209e49a902f24d4037926aa19453550c869aa86134d54229a6aa094d3540ca69aa86534d44329a6a8138b35308a35a984516d44228f6a8530a754290d3aa8442dd55249a1aa914d0d548a1c682c70e350a6b05a853542d5494616aa4630b5127185aa924c2d548a616a14d30b4525985a291cc2d5494496aa4624b5513125aa19892d449c496aa4924b5522925aa89492d50ca496a24d24b4525925a28ac92d10d64968a4724b4513925a219c92d049e496822f24b4037925a813992d5492296aa4514b51268a5aa30352d5490696aa4434b51261a5aa904d2d5412696a84934b51249a5aa924d2d1492696aa0534b54229a5a8914d2d548a6968a4534b51069a5a8134d2d548a196aa442cb5123165a291472d1488796aa450ab5522835aa9103ad54821d6aa050eb5422875a89143ad548a1d68a450eb588a8b86c1545a35448ab1aa450d2c5828e9685143cb54922959b0514ad5228a56c51452b641a295b04d14ad1268a56853452b069a295a848d4ad51302d6a19116b50c18b5831b191d5086a8e686c4275492a139a1b049d5248a4e68645275490a93b211169d8288b4e89445a7549282baa49095d124a4aea92450f5492217a84950bd524825ea92052f5482297aa0914bd4248a5e892452f54922978a4914bd4242a5ea10352f
def bias925 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff
theorem shaped925 : pool925 = values yy925 := by decide +kernel
theorem total925 : bias925 = high yy925 := by decide +kernel
theorem count925 : 328=yy925.length := by decide +kernel
def chartx925w0 : Bins := [labels 4 0xef00ee00ed0093,labels 4 0x12f00f3002c001b,labels 2 0x13e002d]
theorem inspectx925w0 : compactInspect dd925 pool925 bias925 328 9653261 328 2 321 5 chartx925w0 := by decide +kernel
theorem blockx925w0 : Blocked dd925 yy925 5 328 := singleStep smallD925 smallY925 shaped925 total925 count925 inspectx925w0 blockx925w1
theorem thin925 : Thin dd925 yy925 5 := finalRows smallY925 blockx925w0
def omit925 : Bucket := []
def perm925 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,321,322,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,323,100,101,324,102,325,103,104,105,106,107,108,109,110,111,326,112,113,327,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320]
theorem choice925 : Span.exactList Quick.yy925 omit925 yy925 perm925 := by decide +kernel
theorem limit925 : Span.Limit 12 5 Fast.src925 := by
  apply Span.submit iso925 Quick.cover925 smallY925 choice925 thin925
  simp [omit925]
#print axioms limit925
def dd926 : Bucket := Quick.dd926
def yy926 : Bucket := Quick.yy926
theorem iso926 : Span.HOK 12 Fast.src926 dd926 [] := by decide +kernel
theorem smallD926 : Tall.Small dd926 := by
  have a : dd926.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY926 : Tall.Small yy926 := by
  have a : yy926.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan926 : Tall.Proof := (.done [4,4,4,8,4,4,4,4,4,4,4,4,4,16,16,4,2,4,16,16,8,2,2,4,4,4,8,8,16,8,1,2,16,4,1,1,8,16,8,2,2,8,8,8,2,2,6,2,2,4,2,4,2,8,8,8,8,8,16,2,16,4,8,8,4,2,2,16,16,16,4,4,2,8,1,1,2,1,8,4,8,9,8,16,8,16,8,1,1,16,1,8,1,4,4,4,16,2,2,2,3,1,2,2,2,1,2,1,1,1,1,1,1,1,1,3,1,2,2,2,2,2,2,2,1,1,2,2,2,16,1,1,2,1,2,1,2,2,2,1,16,1,2,16,1,16,1,2,1,2,16,16,16,16,16,16,16,16,16,1,1,16,2,2,1,1,2,4,2,2,2,4,4,1,1,1,1,1,1,2,8,4,16,2,1,8,1,1,1,1,8,1,8,8,8,4,8,8,8,8,1,8,1,1,8,8,1,1,1,1,8,1,1,1,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem col926 : Tall.check dd926 (yy926.take 263) 5 plan926 := by decide +kernel
theorem blockx926w0 : Blocked dd926 yy926 5 263 := terminal smallY926 (by decide +kernel) (Tall.checkSound smallD926 _ col926)
theorem thin926 : Thin dd926 yy926 5 := finalRows smallY926 blockx926w0
theorem limit926 : Span.Limit 12 5 Fast.src926 := Span.submitDirect iso926 Quick.cover926 thin926
#print axioms limit926
def dd927 : Bucket := Quick.dd927
def yy927 : Bucket := Quick.yy927
theorem iso927 : Span.HOK 12 Fast.src927 dd927 [] := by decide +kernel
theorem smallD927 : Tall.Small dd927 := by
  have a : dd927.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY927 : Tall.Small yy927 := by
  have a : yy927.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan927 : Tall.Proof := (.done [2,8,2,2,2,2,2,2,2,2,1,2,2,2,1,2,1,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,8,8,2,1,1,4,1,1,1,1,1,1,1,1,1,1,2,2,4,1,1,1,16,4,4,4,1,8,8,16,16,8,4,16,16,4,4,4,4,4,1,4,1,2,2,8,8,8,1,8,4,1,1,8,1,1,4,12,8,4,8,24,8,8,8,8,24,8,8,8,8,8,8,8,4,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,8,4,8,4,8,8,4,4,4,1,2,2,2,2,4,4,12,4,8,4,4,4,4,4,4,8,4,4,4,4,2,2,2,2,2,18,2,2,2,2,2,2,16,2,16,2,2,4,16,16,2,2,2,2,2,8,8,8,2,4,4,4,8,8,8,8,8,8,8,8,8,8,8,8,4,4,2,2,2,2,1,16,1,1,1,1,4,4,4,1,4,4,1,4,4,4,4,4,4,1,1,1,1,1,1,1,8,1,4,8,8,8,8,16,8,8,8,8,16,16,16,4,4,16,4,2,2,2,2,16])
theorem col927 : Tall.check dd927 (yy927.take 272) 5 plan927 := by decide +kernel
theorem blockx927w0 : Blocked dd927 yy927 5 272 := terminal smallY927 (by decide +kernel) (Tall.checkSound smallD927 _ col927)
theorem thin927 : Thin dd927 yy927 5 := finalRows smallY927 blockx927w0
theorem limit927 : Span.Limit 12 5 Fast.src927 := Span.submitDirect iso927 Quick.cover927 thin927
#print axioms limit927
def dd928 : Bucket := Quick.dd928
def yy928 : Bucket := [52763663,178409575,168179911,134961351,168138951,168237255,34449607,143349831,42833991,176527431,176789575,42838087,177418311,44683335,9140359,42776711,143341703,143349895,42834055,176527495,176789639,76245127,42838151,109684871,109881479,210446471,210454663,109883527,210448519,109695111,42234971,44323931,151337291,134961363,202066131,36032723,101503187,168251603,103174355,103399635,143349843,177412179,76245075,210446419,177416275,210454611,210448467,44389523,143349907,103403667,210456723,177420307,202935011,68987587,135736003,202058435,202582723,69085891,202779331,203041475,1012419,67859139,68055747,9812547,109687363,42840707,109687427,109884035,10869891,172267749,1030341,34060485,168270021,14464069,42842181,13229189,15326213,155392345,203525529,79852329,103403729,103207121,85243217,69120337,6065889,68980449,72912609,207129313,103191265,207129825,86688609,1030849,69118657,13875777,14465601,15326337,169949246,174135358,176501022,44381214,176759470,46215982,174143534,169037942,171004022,171069558,175181942,34829366,101921846,101937206,175198262,134961366,168243542,36861014,143341654,175214678,177423510,143349910,43217942,139037414,54629094,173114086,172071142,177426534,175214694,100774822,100873126,43198118,101918374,109258406,210315942,109261478,210444966,177414822,62987430,109261990,177415334,12808998,75723558,79852326,109261606,109277478,13854246,13857318,13857830,43217958,47281190,899782,998086,168245446,47297094,109687430,42842246,44332122,101913458,101921586,101823314,101921618,69104210,207129314,13857570,14465602,34026812,42804908,100905892,84129188,69117604,1030852,101918520,69839784,103392168,103393704,101954384,43152470,44201046,9140310,143349846,177426518,210454675,210454678,751815,899271,997575,168376519,9140295,176764999,9140307,177748051,899779,998083,1013955,10271299,176497807,168241351,168243399,168245383,33929415,34027719,34420935,168114375,42317895,176502855,34453639,34453701,42842245,34191559,34445511,168401095,168401107,34459859,36294867,103387347,101298883,103403715,168401110,34452166,34453702,103403730,102879443,103076051,103338195,9287815,42842119,9288259,9288323,42842243,9287751,42580039,13220422,42842182,135737683,202584403,202781011,144324691,177354835,76247175,210456711,210456726,9288262,13417030,42840646,14463558,9288326,42840710,109884038,76247619,76247683,76247686,76247634,103403731,69849299,101306579,202068179,103370963,76247123,103403603,210456659,210446915,210446979,210446982,210446930,168245447,134691015,134953159,167983303,168245319,143341639,176371783,143341651,177420371,143865939,169031763,168245443,177420355,168245445,151206233,155400521,177420369,176500827,43202643,176371795,176765011,177289299,109277267,109670483,177418323,176371798,176765014,43216982,44658774,177418326,42807898,177420370,42842247,42317959,42580103,176371847,42809479,176502919,176765063,109277319,109670535,42840199,109686919,42809415,42823763,109867091,34453703,34388167,34451655,42842183,34453575,42776647,42840135,34452163,101495491,34453699,42840643,109883971,42842179]
theorem iso928 : Span.HOK 12 Fast.src928 dd928 [] := by decide +kernel
theorem smallD928 : Tall.Small dd928 := by
  have a : dd928.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY928 : Tall.Small yy928 := by
  have a : yy928.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan928 : Tall.Proof := (.done [2,2,1,8,8,8,1,2,8,8,8,8,2,2,16,1,8,8,8,8,8,16,8,8,1,16,16,1,1,1,2,2,2,8,8,2,1,2,2,8,2,8,1,1,2,2,2,2,2,8,2,2,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,2,8,1,1,8,1,8,8,2,2,8,2,8,8,1,1,1,1,1,1,8,1,1,1,1,4,1,8,2,2,2,2,16,4,4,4,2,2,4,4,4,4,2,8,4,4,4,8,4,16,4,8,16,8,8,4,4,4,4,4,4,16,4,4,4,4,16,4,4,4,4,4,4,4,4,4,4,4,4,16,4,4,4,16,16,2,4,4,4,4,1,1,4,16,4,16,1,4,1,1,4,16,16,16,4])
theorem col928 : Tall.check dd928 (yy928.take 173) 5 plan928 := by decide +kernel
theorem blockx928w21 : Blocked dd928 yy928 5 173 := terminal smallY928 (by decide +kernel) (Tall.checkSound smallD928 _ col928)
def pool928 : ℕ := 0x146dc219a32c90c51b648620db8c330659618836cb0c51b608e28cb847106dc238a36e11c41b618e20cb8c7106dc639a31c14c51ae0a628d3847344d8438a36c21cd12e10e68370875449c43aa14e21c51a710ea833887144dc438a16e21c51b710ea933852146992d2a4cc158552e0ac29370565449c2b2a0ce15952660a66897053341b829aa44e14d51270a6a8338531499c29aa14c16d52670a294339494819caca81ce3155267086a0738c35099c29a24ce14d52670a688b38535419c23a22ce11d40e708ea0338c74059c63a01ce31d40e718ec8b2a526459543322caa0d9165486c8b5053314e829922dc14cc52a1a6c0b50d3304e86990a7434cc53a1a648b7252245b943122dca0c916e48668cb286146d9430236ea181b9648c28db2460665d230236e919916a12cc8b5087245b843aa48e14d13470a6c16315360998a9a05cc54c51b708c0c9ba46144dc238236e11c51b710608dba83046dd218a36e01c11b710e628d0d331268699887434cc53a1a420db8c6106d96328266358c53a186609b2c3314c86988a7434c41ba1a6a0998d3504cc638836631c413718e28db885106dc628836e21d50a708e285b8475029c638834e31c40e718e205b8c75039c43a81cc31d40e518ea85248f04e5d21803de30c01e758600dbac354c1c29822de14d512708e08b78475049c63803ce31c01b718e00b78c7645a44b322d224d526a0ac88b5856045bc2b0a89d158524e8ac613b350314d4d418a68ea085357506132738007dd62107a9a90a076b48603b3a41469356081cd4f01b974840d3732262c45711079c948c2666a4611b3523099999184c4dc8548e8b428db886344d9430b46c91940e718c00f3ac6006dd630b45d098526e84c0d37426069b913034d9898d06e24c68333262613993120dcc98186e64ca9324a63419a530f047299526454cc8b22a634199533224aa98d064d4c61326a61499353180cce98c03674ca719066549a833290663994a305cc34192e6424c5730a4dd059116b12ca934496538c82b222ce158464e8aca073156405ac6b29c540d8c26e06c6133436109ba1b29c441d9464a0eca315076509a83b2984e0b8582665ca8922ae1529a0f2a14c4794c2307ca21383e074ee408372e9041a7748241eaac1007dd6094ab0d858b119c262692e162c457091623b848391dc205c8ee120f58a89452d544c4da1a2629d0d12613994b086366528632b20e9dc05064ee428a36e1141b9688aa0798c5103dc62803ee31548931ca0a5dc8334659419a26ca0c51b6506689b24304add219039cb0c816e58600f72c360d1561b058ab0c83c5586c132ac36059561a05cab0c8395586c188ae35499c09b22d424cc53a12688b5893152aa49b22cc14d91690a6a9328536459429922da14d52630a688b5853314e0699899434d40ea1a660cd0d3112e869b02d234d016b1a6905394b1522a2d8a11d16cd13a10ec8b30873465843b22d221d916510e68ca887344d4438a36a21c916d10ea899887542cc438a36621d116b10e88b38871465c43822de21c553a08ea933047146d423aa26611d50b308e28d9847445ac238836a31d40e318ea0598c7405ac63a818e31d544a0ce3251c0f
def bias928 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped928 : pool928 = values yy928 := by decide +kernel
theorem total928 : bias928 = high yy928 := by decide +kernel
theorem count928 : 320=yy928.length := by decide +kernel
def chartx928w20 : Bins := [labels 17 0xab00a900a500a20066005b004f004e004d00440042004100380037003600200000,labels 30 0xaa00a400a3009f0082007d007900770064005f005c005a005900570056005500540043003e003d003c003b00390035003400310018001700160006,labels 10 0xac00a800a6009c0080007e005800530052003a]
theorem inspectx928w20 : compactInspect dd928 pool928 bias928 320 8540246 178 2 173 5 chartx928w20 := by decide +kernel
theorem blockx928w20 : Blocked dd928 yy928 5 178 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w20 blockx928w21
def chartx928w19 : Bins := [labels 9 0xa2007c00780073006a0058005400520000,labels 10 0x9c00960092007d007a007900660065005e0049,labels 3 0x4500200004]
theorem inspectx928w19 : compactInspect dd928 pool928 bias928 320 210454674 180 2 178 5 chartx928w19 := by decide +kernel
theorem blockx928w19 : Blocked dd928 yy928 5 180 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w19 blockx928w20
def chartx928w18 : Bins := [labels 11 0x68005a00580051004f004e002600250023001f0000,labels 26 0x99009200910090008f00890086007b007600b30074007300b100ae00ad006e006a006900670063006200610044002f00130001,labels 30 0xab00aa00a900a600a500a400a300a0009f009b0096008e008c008b008a0088008500840083008200810080007f007e007d00790078007700650064,labels 14 0xac00a800a2009d009c009a008d0087007c00710070006d006c006b]
theorem inspectx928w18 : compactInspect dd928 pool928 bias928 320 538691 192 1 180 5 chartx928w18 := by decide +kernel
theorem blockx928w18 : Blocked dd928 yy928 5 192 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w18 blockx928w19
def chartx928w17 : Bins := [labels 10 0xa100a0009900b00069005e004d004c002d0028,labels 10 0xaa00a900a8009e005a00560055005400530052,labels 7 0xac00ab009d009c009b009a004f,labels 3 0x9f00590057]
theorem inspectx928w17 : compactInspect dd928 pool928 bias928 320 168108167 196 1 192 5 chartx928w17 := by decide +kernel
theorem blockx928w17 : Blocked dd928 yy928 5 196 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w17 blockx928w18
def chartx928w16 : Bins := [labels 7 0xa800a500a0009a00b30074006e,labels 4 0xaa00a6009f005a,labels 1 0x4f]
theorem inspectx928w16 : compactInspect dd928 pool928 bias928 320 33896519 202 2 196 5 chartx928w16 := by decide +kernel
theorem blockx928w16 : Blocked dd928 yy928 5 202 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w16 blockx928w17
def chartx928w15 : Bins := [labels 15 0xa800a0009a0090008f008e008b008a0089007b006e006900680067004f,labels 3 0x9f0079006a,labels 2 0x7400b1]
theorem inspectx928w15 : compactInspect dd928 pool928 bias928 320 34453637 205 2 202 5 chartx928w15 := by decide +kernel
theorem blockx928w15 : Blocked dd928 yy928 5 205 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w15 blockx928w16
def chartx928w14 : Bins := [labels 16 0xa6005d005a00530052004f004e0049003b003a003900380036002b002a00c1,labels 25 0x9d009a00990090007b00b1006a0069006800670060005e004d003f0033002d002c00290020001f001e000c00c900010000,labels 33 0xa800a2009b00920091008f008e008d008c008b008a00890088008500810080007f0076007400ae00ad00710070006e006d006c006b0066006500630062006100c0,labels 1 0xa0]
theorem inspectx928w14 : compactInspect dd928 pool928 bias928 320 34181314 218 1 205 5 chartx928w14 := by decide +kernel
theorem blockx928w14 : Blocked dd928 yy928 5 218 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w14 blockx928w15
def chartx928w13 : Bins := [labels 11 0xa100a00089008600720065005e005d004d00490020,labels 15 0xa800a600a300a20090008f008e008800850084008200810080007f0064,labels 2 0x700062]
theorem inspectx928w13 : compactInspect dd928 pool928 bias928 320 102813907 221 2 218 5 chartx928w13 := by decide +kernel
theorem blockx928w13 : Blocked dd928 yy928 5 221 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w13 blockx928w14
def chartx928w12 : Bins := [labels 21 0xaa00a800a600a2009d009b009a008d008c008b008a0087008300810080007e006d006c00580051004f,labels 28 0xa0009200910090008f008e008900880085007c007b0079007800760074007300b100ad0071006e006b006a006900680067006500610001,labels 2 0x7f00ae]
theorem inspectx928w12 : compactInspect dd928 pool928 bias928 320 9287683 226 2 221 5 chartx928w12 := by decide +kernel
theorem blockx928w12 : Blocked dd928 yy928 5 226 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w12 blockx928w13
def chartx928w11 : Bins := [labels 9 0xa200a0009b009a0074006e002f00250023,labels 10 0xaa00a800a6005a0058005600540051004f004e,labels 6 0x5900570055002600db00da]
theorem inspectx928w11 : compactInspect dd928 pool928 bias928 320 9025606 230 2 226 5 chartx928w11 := by decide +kernel
theorem blockx928w11 : Blocked dd928 yy928 5 230 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w11 blockx928w12
def chartx928w10 : Bins := [labels 23 0xab00aa00a900a600a500a3009f00840082008000790077006400590057005600550054004e004c004b0034001d,labels 24 0xa800a400a200a0009700d7009200910090008f008e008d008c008b008a00890087008600830081007f007e007d0065,labels 18 0xd9009800e500e400d800930078005f005000cc0045004400d50012000d000800ce0000]
theorem inspectx928w10 : compactInspect dd928 pool928 bias928 320 135409747 235 2 230 5 chartx928w10 := by decide +kernel
theorem blockx928w10 : Blocked dd928 yy928 5 235 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w10 blockx928w11
def chartx928w9 : Bins := [labels 15 0x9f005900570056005500540052004e004d003f003a00360035003400e8,labels 12 0xa2009900710070006900660061006000e6001f001e0000,labels 6 0x9c007c0073006a005e0020]
theorem inspectx928w9 : compactInspect dd928 pool928 bias928 320 76238982 238 2 235 5 chartx928w9 := by decide +kernel
theorem blockx928w9 : Blocked dd928 yy928 5 238 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w9 blockx928w10
def chartx928w8 : Bins := [labels 18 0xa800a2007c00740073006e006a0069006800670061004d00480033002c002900ea00e7,labels 17 0xab00b3005f005a00590057005600510050004e00b2002d002b002a00da0022001a,labels 2 0x7a0045]
theorem inspectx928w8 : compactInspect dd928 pool928 bias928 320 9220614 245 2 238 5 chartx928w8 := by decide +kernel
theorem blockx928w8 : Blocked dd928 yy928 5 245 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w8 blockx928w9
def chartx928w7 : Bins := [labels 21 0x86007c007a007900590057005600550054004e004900480045000900c900c800060005000400c700c4,labels 14 0x73006a00660063006200610060004d0020001f00130002000000c0,labels 1 0x69]
theorem inspectx928w7 : compactInspect dd928 pool928 bias928 320 76247554 249 2 245 5 chartx928w7 := by decide +kernel
theorem blockx928w7 : Blocked dd928 yy928 5 249 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w7 blockx928w8
def chartx928w6 : Bins := [labels 18 0xa600a400a3009f007d007a007900770064005c00590057005600550054004e0045003a,labels 25 0xa800a500a200960095008e008c0088008700860085008300810080007f007e00740070006c0066006500630062006000c0,labels 7 0x9b007c00780073006a00610002]
theorem inspectx928w6 : compactInspect dd928 pool928 bias928 320 67719251 257 2 249 5 chartx928w6 := by decide +kernel
theorem blockx928w6 : Blocked dd928 yy928 5 257 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w6 blockx928w7
def chartx928w5 : Bins := [labels 11 0x9900540052004900dc002400d200d1001f001e0000,labels 16 0x92007c007a007800730071006e006a006900680061002f002600db00da0023,labels 6 0x63005800510045000400ce]
theorem inspectx928w5 : compactInspect dd928 pool928 bias928 320 210446850 261 2 257 5 chartx928w5 := by decide +kernel
theorem blockx928w5 : Blocked dd928 yy928 5 261 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w5 blockx928w6
def chartx928w4 : Bins := [labels 16 0xaa00a600a3009f00f4009700f300f1008b007d00790078006400430024001b,labels 13 0xd900990092007c0073006e006a00690068006300dc00db001f,labels 2 0x860065]
theorem inspectx928w4 : compactInspect dd928 pool928 bias928 320 134428737 278 2 261 5 chartx928w4 := by decide +kernel
theorem blockx928w4 : Blocked dd928 yy928 5 278 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w4 blockx928w5
def chartx928w3 : Bins := [labels 51 0xd9009a008a007c007a0078007300d6006f006e006a0069006800670061005800510050004400d5003100ff002700d3002600fd00fc002500dc00db002400da00fb00fa00f900d2002300d1002200d0002100ec001c00110010000500cf000400ce00030000,labels 24 0xab00a800840079005c005a005600550054004e004d004800f60102003b003a0039003500f900eb001a00190015000e,labels 21 0xaa00a900a600a500a000f7010300f20090008f008e008b008900820080004f004c004b00e0003e00dd,labels 8 0x9f0077005f00590057004500340018]
theorem inspectx928w3 : compactInspect dd928 pool928 bias928 320 42020946 293 1 278 5 chartx928w3 := by decide +kernel
theorem blockx928w3 : Blocked dd928 yy928 5 293 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w3 blockx928w4
def chartx928w2 : Bins := [labels 11 0xaa00a900a8009e007c005a00560055005400530052,labels 10 0xa000f8009a006e0069006800670061004f002d,labels 9 0xab00a1009f01040073006a005e00590057]
theorem inspectx928w2 : compactInspect dd928 pool928 bias928 320 42020999 304 2 293 5 chartx928w2 := by decide +kernel
theorem blockx928w2 : Blocked dd928 yy928 5 304 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w2 blockx928w3
def chartx928w1 : Bins := [labels 17 0xab00a900a5009f0084007c007a00790077005a00590057005600550054004e004d,labels 20 0xa800a0009a0090008f008e008b008900880086008500b300740073006e006a0069006800670061,labels 10 0xaa00a60103008a008200810080007f0078004f]
theorem inspectx928w1 : compactInspect dd928 pool928 bias928 320 42741827 307 2 304 5 chartx928w1 := by decide +kernel
theorem blockx928w1 : Blocked dd928 yy928 5 307 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w1 blockx928w2
def chartx928w0 : Bins := [labels 12 0xa900a800a601040103008400820081008000b3004f004e,labels 20 0xa0009a0090008f008e008b0089008800860085007b007400b1006e006a0069006800670061004d,labels 2 0x8a007f]
theorem inspectx928w0 : compactInspect dd928 pool928 bias928 320 34385987 320 2 307 5 chartx928w0 := by decide +kernel
theorem blockx928w0 : Blocked dd928 yy928 5 320 := singleStep smallD928 smallY928 shaped928 total928 count928 inspectx928w0 blockx928w1
theorem thin928 : Thin dd928 yy928 5 := finalRows smallY928 blockx928w0
def omit928 : Bucket := []
def perm928 : Bucket := [192,0,1,180,181,307,196,205,308,182,197,261,262,263,264,198,199,183,2,3,206,4,207,5,6,193,309,194,184,226,310,311,200,227,312,265,266,267,304,201,185,7,8,9,10,11,313,12,13,14,221,293,202,294,295,15,195,16,296,297,298,299,17,18,19,20,21,22,23,24,25,26,235,300,301,302,303,27,28,29,236,222,30,31,278,32,33,208,34,209,35,210,249,250,251,218,36,219,220,37,252,253,38,211,39,230,231,232,186,268,279,269,270,271,280,281,282,233,234,187,40,41,42,43,44,45,254,283,305,284,306,46,285,255,256,47,48,178,49,50,51,52,188,189,53,54,55,56,57,58,59,60,61,62,314,212,315,190,316,272,213,223,63,191,257,245,317,64,318,319,273,224,258,246,65,66,67,68,225,69,70,71,203,274,72,73,74,75,204,76,275,77,78,79,276,80,81,82,83,277,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,214,112,113,173,174,175,114,286,287,176,288,289,290,177,115,116,117,179,237,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,215,216,149,238,228,239,240,150,241,229,242,259,247,243,151,244,152,291,153,154,155,217,156,157,260,248,158,292,159,160,161,162,163,164,165,166,167,168,169,170,171,172]
theorem choice928 : Span.exactList Quick.yy928 omit928 yy928 perm928 := by decide +kernel
theorem limit928 : Span.Limit 12 5 Fast.src928 := by
  apply Span.submit iso928 Quick.cover928 smallY928 choice928 thin928
  simp [omit928]
#print axioms limit928
def dd929 : Bucket := Quick.dd929
def yy929 : Bucket := Quick.yy929
theorem iso929 : Span.HOK 12 Fast.src929 dd929 [] := by decide +kernel
theorem smallD929 : Tall.Small dd929 := by
  have a : dd929.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY929 : Tall.Small yy929 := by
  have a : yy929.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan929 : Tall.Proof := (.done [4,1,4,4,4,4,2,4,2,2,2,4,4,8,2,4,4,4,4,4,2,4,2,2,2,4,4,2,4,2,2,2,2,2,2,4,2,2,2,2,8,1,1,1,1,8,1,1,1,1,1,4,2,1,4,1,8,1,1,8,8,1,2,8,2,2,4,8,1,8,2,8,4,4,1,8,4,4,4,1,2,1,1,1,4,4,2,4,4,2,2,4,1,1,8,1,4,1,4,4,2,1,1,1,2,2,2,2,2,1,2,8,1,1,8,1,2,1,1,1,1,1,1,8,1,1])
theorem col929 : Tall.check dd929 (yy929.take 126) 5 plan929 := by decide +kernel
theorem blockx929w0 : Blocked dd929 yy929 5 126 := terminal smallY929 (by decide +kernel) (Tall.checkSound smallD929 _ col929)
theorem thin929 : Thin dd929 yy929 5 := finalRows smallY929 blockx929w0
theorem limit929 : Span.Limit 12 5 Fast.src929 := Span.submitDirect iso929 Quick.cover929 thin929
#print axioms limit929
def dd930 : Bucket := Quick.dd930
def yy930 : Bucket := Quick.yy930
theorem iso930 : Span.HOK 12 Fast.src930 dd930 [] := by decide +kernel
theorem smallD930 : Tall.Small dd930 := by
  have a : dd930.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY930 : Tall.Small yy930 := by
  have a : yy930.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan930 : Tall.Proof := (.done [1,1,1,1,3,1,1,1,1,1,1,1,4,4,4,4,12,4,4,8,4,4,4,4,1,4,4,1,1,4,4,1,1,1,1,1,1,8,16,4,4,4,4,4,5,1,1,1,1,1,1,16,1,2,1,1,1,1,1,1,2,6,8,2,8,2,8,8,8,8,4,8,8,8,8,2,8,2,8,8,8,2,2,8,8,4,8,8,8,8,8,8,8,2,6,8,2,4,8,8,4,2,16,8,8,8,8,4,8,8,16,2,4,4,8,16,16,16,8,16,16,8,8,4,12,8,4,6,2,8,8,12,4,4,4,4,2,4,4,2,8,8,8,16,4,8,4,2,8,4,4,8,4,4,2,4,8,8,4,8,8,4,4,4,4,2,4,2,4,1,2,1,1,4,1,2,2,2,8,2,8,8,8,2,2,16,8,2,4,2,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,8,16,4,4,4,4,4,4,4,4,4,1,4,1,8,4,4,4,8,4,4,4,16,16,8,8,8,2,1,16,4,16,4,4,4,8,4,2,16,1,4,1,1,1,16,4,4,4,4,4,2,1,2,4,1,4,4,4,8,4,8,8,8,4,8,4,16,4,2,4,4,4,16,1,4,4,4,1,2])
theorem col930 : Tall.check dd930 (yy930.take 286) 5 plan930 := by decide +kernel
theorem blockx930w0 : Blocked dd930 yy930 5 286 := terminal smallY930 (by decide +kernel) (Tall.checkSound smallD930 _ col930)
theorem thin930 : Thin dd930 yy930 5 := finalRows smallY930 blockx930w0
theorem limit930 : Span.Limit 12 5 Fast.src930 := Span.submitDirect iso930 Quick.cover930 thin930
#print axioms limit930
end Ribbon
