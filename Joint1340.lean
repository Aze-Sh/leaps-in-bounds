import Simples
import FamilyLists
import ScreenGroup167
import ScreenGroup168
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1340 : Bucket := Quick.dd1340
def yy1340 : Bucket := Quick.yy1340
theorem iso1340 : Span.HOK 12 Fast.src1340 dd1340 [] := by decide +kernel
theorem smallD1340 : Tall.Small dd1340 := by
  have a : dd1340.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1340 : Tall.Small yy1340 := by
  have a : yy1340.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1340 : Tall.Proof := (.done [8,8,8,8,8,8,1,8,1,8,8,8,4,8,8,8,8,8,8,4,4,4,4,8,8,1,1,8,8,8,8,8,4,4,4,4,4,4,2,3,1,1,1,1,1,1,1,2,2,2,1,1,1,2,1,1,1,1,2,1,1,16,2,2,2,1,1,1,1,1,1,16,1,1,2,6,2,2,2,4,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,4,2,2,2,8,8,2,3,1,1,2,8,2,1,1,1,1,1,1,2,1,1,1,1,2,10,2,2,8,8,2,2,2,8,2,2,2,2,1,2,1,1,2,1,1,1,2,2,2,4,1,4,4,2,4,2,4,2,2,2,2,1,2,2,2,2,2,2,2,2,2,8,4,1,8,2,2,4,1,2,2,2,4,4,4,2,6,2,2,2,4,4,4,4,4,4,4,2,2,2,4,4,4,2,2,2,2,2,6,2,2,2,2,4,4,2,2,2,4,4,4,4,2,2,4,2,4,4,4,4,4,4,4,8,8,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,2,2,2,2,1,1,8,2,8,8,2,2,2,2,2,1,8,8,8,2,1,4,2,1,1,2,1,2,4,2,2,1,2,1,1,1,4,4,4,2,6,2,2,2,2,4,4,4,2,2,2,2,2,2,4,4,4,4])
theorem col1340 : Tall.check dd1340 (yy1340.take 406) 5 plan1340 := by decide +kernel
theorem blockx1340w0 : Blocked dd1340 yy1340 5 406 := terminal smallY1340 (by decide +kernel) (Tall.checkSound smallD1340 _ col1340)
theorem thin1340 : Thin dd1340 yy1340 5 := finalRows smallY1340 blockx1340w0
theorem limit1340 : Span.Limit 12 5 Fast.src1340 := Span.submitDirect iso1340 Quick.cover1340 thin1340
#print axioms limit1340
def dd1341 : Bucket := Quick.dd1341
def yy1341 : Bucket := Quick.yy1341
theorem iso1341 : Span.HOK 12 Fast.src1341 dd1341 [] := by decide +kernel
theorem smallD1341 : Tall.Small dd1341 := by
  have a : dd1341.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1341 : Tall.Small yy1341 := by
  have a : yy1341.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1341 : Tall.Proof := (.done [2,1,8,4,1,1,1,1,1,1,2,2,2,3,2,2,2,1,2,1,1,2,2,2,2,1,2,1,2,2,1,2,2,2,1,2,2,2,2,2,1,2,2,1,2,1,16,2,2,2,2,2,2,16,1,16,16,16,1,16,3,1,2,2,1,2,3,1,1,16,2,1,2,1,2,1,2,1,1,1,2,1,16,16,16,3,1,1,16,2,1,1,1,16,16,3,16,16,16,2,1,1,1,1,1,2,1,16,16,2,3,1,1,16,2,1,1,1,1,1,2,2,2,1,1,2,1,2,2,2,2,2,2,1,4,1,1,16,1,16,1,1,1,16,1,8,1,1,1,1,1,1,1,8,1,1,1,1,1,1,4,1,4,1,4,1,4,1,1,2,2,16,1,16,1,1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,2,1,8,8,4,4,8,4,4,4,8,8,1,4,4,2,2,2,4,2,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,16,1,2,4,8,1,1,1,2,1])
theorem col1341 : Tall.check dd1341 (yy1341.take 249) 5 plan1341 := by decide +kernel
theorem blockx1341w0 : Blocked dd1341 yy1341 5 249 := terminal smallY1341 (by decide +kernel) (Tall.checkSound smallD1341 _ col1341)
theorem thin1341 : Thin dd1341 yy1341 5 := finalRows smallY1341 blockx1341w0
theorem limit1341 : Span.Limit 12 5 Fast.src1341 := Span.submitDirect iso1341 Quick.cover1341 thin1341
#print axioms limit1341
def dd1342 : Bucket := Quick.dd1342
def yy1342 : Bucket := Quick.yy1342
theorem iso1342 : Span.HOK 12 Fast.src1342 dd1342 [] := by decide +kernel
theorem smallD1342 : Tall.Small dd1342 := by
  have a : dd1342.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1342 : Tall.Small yy1342 := by
  have a : yy1342.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1342 : Tall.Proof := (.done [8,2,2,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,4,4,4,4,4,4,4,8,8,8,8,8,8,8,8,8,8,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,1,1,3,2,1,1,1,1,2,1,1,1,2,1,2,2,1,1,1,3,1,1,1,1,2,3,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,2,1,1,2,4,2,8,16,8,16,1,1,8,2,4,2,2,2,2,1,2,2,1,1,4,4,4,4,1,1,1,2,1,1,1,8,1,2,1,1,2,2,1,1,1,1,1,16,2,1,1,1,1,1,2,1,1,1,1,1,4,4,4,4,16,4,1,4,1,2,8,8,8,8,8,8,2,8,2,2,2,16,8,2,2,2,8,8,8,4,1,16,2,2,2,2,8,2,2,16,2,2,16,4,2,4,2,4,4,4,4,4,4,4,4,4,4,4,4,1,4,2,4,4,4,4,8,4,4,4,4,2,2])
theorem col1342 : Tall.check dd1342 (yy1342.take 309) 5 plan1342 := by decide +kernel
theorem blockx1342w0 : Blocked dd1342 yy1342 5 309 := terminal smallY1342 (by decide +kernel) (Tall.checkSound smallD1342 _ col1342)
theorem thin1342 : Thin dd1342 yy1342 5 := finalRows smallY1342 blockx1342w0
theorem limit1342 : Span.Limit 12 5 Fast.src1342 := Span.submitDirect iso1342 Quick.cover1342 thin1342
#print axioms limit1342
def dd1343 : Bucket := Quick.dd1343
def yy1343 : Bucket := [204546607,204253703,142744821,136988917,155209333,155339381,155339893,153766005,209853621,143797429,206577205,160574517,209853669,206183013,60302457,52936793,61259865,8873369,8889753,8905113,44523673,27713817,61325337,177220849,168447217,176311537,176704753,168463601,168478961,159534449,152243569,160566641,59272305,60304497,160632113,3821025,11685345,12078561,45116641,27815265,153767265,160583009,60320865,4083137,2371054,35925230,170142958,136588526,168045806,169880814,170134766,170140910,170141934,2375022,136584558,19148142,153365870,136588654,151268718,153103726,153357678,19150190,153359726,153363822,153364846,38025838,172235374,172239470,6569070,40119406,52702318,153365614,170142830,172239982,56634478,40122478,103033518,170142894,6568750,73677614,69483310,71580462,73415470,73669422,73673518,86256430,90188590,73675566,86258478,90190638,6569262,73669934,203693358,205790510,153365806,73677102,40122926,107231790,73677358,103037486,105134638,106969646,107223598,107227694,107229742,107231278,40119502,170142926,172240078,153365838,107227790,73677582,107231758,2375142,170142950,153365862,103037606,73677606,107231782,107231878,75084294,54553914,62926138,56650042,2387434,33844714,35679722,10759658,44314090,35925482,42216938,44051946,35933674,44305898,35939818,44312042,35940842,44313066,35941610,44313834,170142954,176434410,170151146,10763626,19164522,52718954,35941738,50621802,52456810,27536746,44313962,52702570,153365866,170143082,58994026,159657322,176434538,60829034,52710762,153374058,170151274,61082986,27538794,52716906,171197802,44317034,52717930,40135786,52718698,56650858,44314026,40123178,107232042,73677610,103037738,105134890,106969898,107223850,107227946,107229994,40135978,52718890,56651050,61091114,107231530,107231786,44314058,40135882,52718922,176958794,61091146,107232010,10763746,35941858,44314082,44317154,36067810,44440034,52718946,61091170,44448162,107232034,16805372,25177596,17065468,25437692,18901500,27273724,19161596,27533820,50359548,58731772,50619644,58991868,52455676,60827900,52715772,54553724,62925948,56649852,94382524,84206012,86270396,89132860,86303036,75016252,107270204,62918364,54553820,62926044,56649948,21130652,29502876,96603548,23226780,96610716,2387436,19164652,17067500,18902508,10759660,27536876,19148268,25439724,27274732,19156460,27528684,86248940,94375404,19162604,27534828,86263276,19163628,27535852,86256108,94382572,94898668,86270444,50605804,19164396,52718828,35941612,50621676,52456684,27536620,44313836,52702444,153365740,170142956,58993900,159657196,176434412,60828908,52710636,153373932,170151148,61082860,52716780,52717804,10763628,203693420,19164524,27536748,153365868,159657324,153374060,27538796,86267244,204220780,94906732,205790828,172240492,105134700,40135788,52718700,56650860,107231340,113784940,204253292,70103148,19164588,27536812,52702892,52718764,61090988,6569772,73670444,73677612,204253484,137702956,171191852,107231788,171256364,19164620,27536844,19287500,27659724,46411468,58994380,62926540,40135884,52718796,56650956,61091020,52841676,61213900,6712716,19295628,23227788,27667852,61091468,44509836,61221516,61278860,52849804,61222028,13056780,7712268,50746100,153766132,61092084,52842740,61214964,52843188,160574644,61223092,10763748,2514404,10886628,19164644,27536868,19287524,27659748,27538916,19289572,84301284,86267364,27661796,50622180,101587684,52718820,61091044,52841700,61213924,10894756,19295652,27667876,27669924,36990628,51670692,52719268,52849316,52849828,61222052,7626532,4143652,25193976,58748408,41971192,50359800,58732024,58740216,25454072,59008504,42231288,50619896,58746360,58992120,59000312,27290104,60844536,44067320,52455928,58747384,60828152,60836344,27550200,44327416,52716024,59007480,60842488,61096440,58748152,59008248,60844280,58748280,59008376,60844408,62942328,60304504,58748344,59008440,60844472,61104568,62942520,58748376,58871256,59008472,59131352,60844504,60967384,61104600,61227480,62942424,29519256,58879384,62942616,59139480,60975512,61235608,59228568,10776040,27553256,61107688,19164648,25456104,59010536,42233320,50621928,27291112,60845544,44068328,52456936,58748392,27536872,44314088,52702696,58994152,60829160,27545064,61099496,44322280,52710888,59002344,60837352,61083112,94899688,27551208,44328424,52717032,59008488,60843496,61097448,27552232,44329448,52718056,59009512,60844520,61098472,27553000,44330216,52718824,59010280,60845288,61099240,27553128,44330344,52718952,59010408,60845416,176958824,171199848,61099368,4041832,27553192,59010472,60845480,61091240,61099432,61105576,61106600,61107368,107232040,61107496,27553224,59010504,60845512,61091272,27676104,61230536,44453320,52841928,59133384,60968392,61099464,61214152,61105608,61228488,61106632,61229512,61107400,61230280,61107528,61230408,27684232,59141512,60976520,61222280,61230472,61236616,61237640,61238408,61238536,58748400,58871280,59008496,59131376,60844528,60967408,61104624,61227504,61231344,58879408,59139504,60975536,61235632,10903008,27553248,61107680,44330464,52719072,59010528,60845536,61091296,4083168,27676128,61230560,44453344,52841952,59133408,60968416,61099488,60313056,61214176,27678176,61105632,61228512,44456416,61106656,61229536,61231584,51670752,61107424,61230304,61107552,61230432,27684256,61238688,44461472,52850080,59141536,60976544,61107616,61222304,61230496,61236640,61237664,61238432,61238560,61107648,61230528,61238656,35941866,35941802,35941834,40136074,44330472,52719080,35941864,61107624,44330408,52719016,61107656,44330440,52719048,61238664,44461448,52850056,61107592,61091178,61089130,61090154,61092202,61090922,61087996,61091964,61091052,61089004,61090028,61090924,61104632,61088248,61104376,61104504,61091304,61105640,61089256,61106664,61090280,61104616,61107432,61091048,61105384,61106408,61107560,61091176,61105512,61106536,61107304]
theorem iso1343 : Span.HOK 12 Fast.src1343 dd1343 [] := by decide +kernel
theorem smallD1343 : Tall.Small dd1343 := by
  have a : dd1343.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1343 : Tall.Small yy1343 := by
  have a : yy1343.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1343 : Tall.Proof := (.done [8,8,2,1,2,2,2,2,2,2,8,2,2,8,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1,2,2,2,2,2,2,16,16,16,16,2,2,2,2,16,4,4,6,2,2,2,2,8,2,4,4,4,6,2,2,2,2,16,8,8,2,4,4,4,4,4,2,2,2,2,2,4,4,2,4,12,4,4,4,4,4,4,4,4,4,8,4,4,4,4,2,4,4,12,4,4,4,4,4,4,4,4,4,2,2,2,4,4,4,8,2,2,4,4,4,8,8,1,2,1,4,4,4,4,5,1,4,4,1,1,1,1,1,1,1,1,2,2,2,4,1,5,4,1,1,4,4,4,2,2,4,2,2,4,4,2,4,4,16,16,16,4,1,4,4,16,4,4,12,4,4,4,4,4,4,4,4,4,16,4,4,4,4,1,1,4,4,4,16,16,1,1,16,16,16,16,16,4,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,1,2,1,4,1,2,1,2,1,1,2,1,1,1,4,3,2,1,2,3,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,2,2,1,2,2,2,2,1,1,4,4,1,4,2,2,2,16,8,4,4,4,2,4,4,2,2,4,4,4,4,4,4,2,1,4,4,4,4,4,4,2,4,4,1,16,16,2,4,2,2,1,1,1,2,1,1,16,16,16,16,16,4,16,4,1,16,4,4,16,2,1,16,16,16,2,1,2,16,2,1,2,2,2,1,16,16,16,2,1,8,1,1,2,1,1,1,2,2,8,1,1,1,1,1,8,8,1,3,1,1,2,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,7,1,1,3,1,1,1,3,2,1,1,1,1,1,1,16,1,3,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,1,4,4,2,1,4,1,16,1,1,4,2,16,16,16,16,2,3,1,1,2,2,1,1,16,1,1,1,1,1,1,1,16,2,2,16,1,16,1,1,2,2,2,1,1,1,1,1,1,1,2,1,1,1,16,2,3,1,1,2,2,1,16,2,3,1,2,2,2,1,2,1,16,1,1,1,1,1,1,16,1,1,2,1,2,3,1,1,2,2,1,1,1,1,1,1,1,1,1,1])
theorem col1343 : Tall.check dd1343 (yy1343.take 582) 5 plan1343 := by decide +kernel
theorem blockx1343w2 : Blocked dd1343 yy1343 5 582 := terminal smallY1343 (by decide +kernel) (Tall.checkSound smallD1343 _ col1343)
def pool1343 : ℕ := 0x3a46c681d234b40e9195a07485ad03a46d681d234740e9193a074859d03a46ce81d230f40e90a7a0748d3d03a425e81d232f40e90b7a0748c2f03a460f81d210fc0e9187e074858d83a428ec1d212760e90b3b074860f83a420fc1d216350e90c5a874852d43a4256a1d216b50e91b62064cdb102a66d881d336c40c91b720548db903a46dc819236d40a91b6a0748db502246de819236f40a91b7a04c8db142246dca11236d50891b7a874cdb003a64dc01d236e00e99b48074cd9403a669a01d332d00e99368074c5b403a46da01d136d00e19b68064cdb402a66da01d336d00699b68074c9ac03a46d601d326700e91b380628ddc03a651e01d324f00e91a78054cb3c03a645e01d232f00699578074c1bc03984de01d226f00e89378070c9bc03264de015326f00e99378034c9bc003e4de01d216f00e81b780708dbc03246de015236f00e91b780348dbc00a65de01d330d80e89a6c070ccb603826db01d328780e9907c0748c3e03a249f01d034f80e1917c0708cbe03824df01c036f80e99b42074cd9103a669881d332c40e99362074c5b103a26d881c336c40699b62074c9a903a46d481d326640e91b32074c93903a469c81d322e40e91972074c1b903a44dc81d126e40e19372064c9b902a64dc81d326e4069937207485b903a06dc81c236e40691b720748da506643b281d236540e91a6a0748cb503a44da81d216d40e81b6a0708db501a46da801ed6340e9135a14689ad0a8c2d681d036b40e11b5a0648dad02a46d680d236b40e9133a0740d9d03846ce819236740a91b3a0348d9d03a449e81d034f40e11a7a0648d3d02a469e80d234f40e9117a0740cbd038465e819232f40a9197a0348cbd05a80de81d206f40e8137a07089bd03244de815226f40e9137a03489bd03a02de81c216f40c90b7a05485bd01a42de81c036f40c81b7a0540dbd03a06de80d036f40c11b7a0508dbd03846de80c236f40491b7a0748dbd01a46de805236f40e1f066074cc3303a269981c332cc0f01b660704db301c26d981e0366c0e990760748c3b03a249d81d034ec0e191760708cbb03824dd81c036ec0f01b4e0748c3703a069b81c232dc0e01b6e073058f03c06c781d034bc0e1195e0700daf03a068f81c2327c0e01b3e074883f03a061f81c230fc0c9187e0548c3f01a461f81d024fc0e80a7e0700d3f032069f815034fc0e81a7e0340d3f038445f81c212fc0e0197e0608cbf028465f81c232fc061197e07009bf03802df818036fc0a01b7e0700dbf01806df801f9d1201d17c9074c59483266ca419335520c91ba90628dd482346ea40d31ad20698b69024cdb480a63da41d306720c99339074859c83246ce43070d720c11bb9034c2bc852455e42832af2049957903486bc81a60de409326f20690b790248dbc80a61de40132ef20290f79074c61689922cb4193295a0e9843d064ca1e83a430f4495247a0c194bd00eb5c180c73b0c1d316460c99b23074e15183a62a8c15395460e90ba3034c5b181626d8c09336c60199b63074c19983264ccc1d216660d81b330648d9982646ccc1e017660e10bb305885d981a60dcc09326e60690b730248db98a352a2c3321d1628d0b8b106a5c58c2ca92c2321d9611907cb00c87e583a42cac19236560c90bab03485b581246dac216d83630b2a1b0d9070d8664386c1b036360c91b1b04c8d8d86443a6c5221736311079b0b5052d8c2c296c2922ab60690d5b12489ad89842d6c49216b60690b5b0248dad8c241d6c0521eb60c91a3b0648c9d83a40cec5122676249133b064899d83a02cec54216762610b3b070859d8a242cec49216760c90b3b054859d81a42cec19036760c11b3b0448d9d83246cec09236760c10bbb0a48c3d85a809ec2d014f61490a7b034853d812469ec29222f6069097b0248cbd85a00dec29206f6069037b02489bd81a02dec0c216f60490b7b03485bd80a42dec09036f60411b7b0248dbd80246dec2e114ce0589a670b841b381c22d9c0a136ce0d81a37078059b83406cdc1e0076e199340f08f15078524e13c2a8079e149186f0a09c3785a029bc1b0343e0f00b1f0680d8f832460fc1d0147e0c81a3f070849f830464fc1c0167e0c01b3f034843f812461fc0d014fe0481a7f03084bf810465fc0c016fe0401b7f0cc876442a639a21d216b10c91b58854c33c422659e21521cf10a90b788448dbc40a43de23321d850e90b5295185a943246d4a13236650a90b728cc87454664392a1d216950d81b4a8648da542646d2a33219951990aca8cc836546603b2a3221d951890eca88c876546643b2a1321d950a90b6a86c0d8d43246c6a13236350c91a5a854872d4a34456a19232b50690d5a87481ad4a244d6a49226b50c9135a87405ad4a842d6a4c216b50e10b5a94485ad49242d6a19216b50a90b5a83485ad43206d6a18236b50891b5a8648dad41246d6a0521eb5289133a950859d4a242cea15216750891b3a854853d422469ea15212f5089197a85481bd42244dea15016f50a10b7a84485bd42a42dea05216f50881b7a8408dbd40246dea1b0349d0f00b4e8680da74479b2063321d431990e8988c8764c6243aa649216b32890b3980487bcc6643a0e2321d871990aa392485a9ca442cce51216670990b338cc8705c664322e3321517199068b8cc0745c6443a2e3121d171190e8b8cc8745c2643a2e2321c972490b4b98883a5cc241d2e2320e970190f4b8ac0665c524332e23219971580acb8a48565c4642b2e2320d971180ecb8888765c4243b2e2321d970190ecb9448595c6242aae1321c370d80b1b948858dca242c6e49216370c90b1b84c858dc0643c6e5221537291069b848874dc924296e49212b7249055b82486adc9240d6e49016b72410b5b90485adc9242d6e09216b7209075b80487adca2428ee5121277289033b944059dca042cee41216772890b3b844859dc0242dee01f26e08e61b1853249ac292a4d610d436b08ac1b3841709bc20b24de101d26f0a64c34c473058e23886c714c906b8a44c35c53049ae2a0ac8f15054678aa2133c550499e2a0a4cf154816788e9f006434dc2322a76099043f0cc821e966410ecb323a6c059193e02c8e6091e589434cac821ce54c9161ab14078d5124596ac821cb5495243aa50931d528494ea9404e75415247aa20873d5859540ec31222f
def bias1343 : ℕ := 0xfffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffcfffffff7ffffff3ffffff9ffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffffdffffffcfffffff7ffffff3ffffff9ffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffaffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1343 : pool1343 = values yy1343 := by decide +kernel
theorem total1343 : bias1343 = high yy1343 := by decide +kernel
theorem count1343 : 629=yy1343.length := by decide +kernel
def chartx1343w1 : Bins := [labels 9 0x1770167012b00df00780075000d00010000,labels 10 0x1520022001f001e000c000a0008000700050002]
theorem inspectx1343w1 : compactInspect dd1343 pool1343 bias1343 629 35941768 599 2 582 5 chartx1343w1 := by decide +kernel
theorem blockx1343w1 : Blocked dd1343 yy1343 5 599 := singleStep smallD1343 smallY1343 shaped1343 total1343 count1343 inspectx1343w1 blockx1343w2
def chartx1343w0 : Bins := [labels 14 0x176016701510150014600e100df00b00078006f0065005200010000,labels 15 0x1a800e7002b0022001e001c001b00180013001200110009000800060005,labels 6 0xeb00e900e8000d000a0004]
theorem inspectx1343w0 : compactInspect dd1343 pool1343 bias1343 629 61087848 629 2 599 5 chartx1343w0 := by decide +kernel
theorem blockx1343w0 : Blocked dd1343 yy1343 5 629 := singleStep smallD1343 smallY1343 shaped1343 total1343 count1343 inspectx1343w0 blockx1343w1
theorem thin1343 : Thin dd1343 yy1343 5 := finalRows smallY1343 blockx1343w0
def omit1343 : Bucket := []
def perm1343 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,582,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,599,150,151,152,153,154,155,156,157,158,159,160,161,162,163,600,164,165,166,601,602,167,168,169,603,583,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,584,186,187,188,189,190,585,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,604,217,218,219,605,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,606,265,266,267,268,269,270,271,272,273,274,275,276,277,607,278,608,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,609,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,610,397,398,399,400,611,401,402,403,404,612,405,406,407,613,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,586,434,587,588,435,436,437,438,439,440,441,442,443,444,614,445,446,447,448,449,450,451,452,453,454,455,456,457,615,458,459,460,461,616,462,463,617,464,465,466,467,618,468,619,469,620,470,471,472,473,621,474,622,623,475,624,476,477,478,479,480,625,481,482,626,627,628,483,484,589,590,591,485,486,487,488,489,490,491,492,493,494,592,593,594,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,595,596,597,515,516,598,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581]
theorem choice1343 : Span.exactList Quick.yy1343 omit1343 yy1343 perm1343 := by decide +kernel
theorem limit1343 : Span.Limit 12 5 Fast.src1343 := by
  apply Span.submit iso1343 Quick.cover1343 smallY1343 choice1343 thin1343
  simp [omit1343]
#print axioms limit1343
def dd1344 : Bucket := Quick.dd1344
def yy1344 : Bucket := Quick.yy1344
theorem iso1344 : Span.HOK 12 Fast.src1344 dd1344 [] := by decide +kernel
theorem smallD1344 : Tall.Small dd1344 := by
  have a : dd1344.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1344 : Tall.Small yy1344 := by
  have a : yy1344.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1344 : Tall.Proof := (.done [8,8,8,8,8,8,2,2,2,2,2,8,8,8,2,8,1,2,1,4,8,8,8,8,8,2,2,1,2,2,4,2,16,2,4,1,2,8,2,8,2,8,1,1,3,1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,16,8,16,1,16,1,1,3,2,1,1,2,1,1,1,1,1,1,1,1,8,8,4,4,2,8,2,1,2,4,1,3,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,2,3,1,4,1,1,4,2,2,1,1,2,16,2,2,2,4,2,1,2,1,9,1,1,1,1,1,8,8,8,1,1,1,1,4,2,2,4,2,16,2,2,2,2,8,4,4,4,8,8,2,8,4,8,9,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,2,8,8,8,2,8,8,8,2,2,4,4,4,8,4,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,2,4,20,4,4,1,1,4,12,8,4,4,2,4,4,4,2,4,2,2,2,16,4,4,16,16,16,4,4,4,4,3,1,4,1,1,4,1,1,1,16,2,2,4,1,1,4,2,2,4,16,4,4,4,4,2,1,4,2,2,2,2,1,4,4,2,4,1,1,1,1,1,1,1,8,4,20,4,4,4,20,4,4,4,4,20,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,2,4,4,4,4,8,4,4,4,4,8,4,4,2,16,16,4,4,4,4,4,1,1,2,1,1,1,2,1,1,2,1,16,16,2,2,2,16,8,4,4,1,1,4,16,16,16,1,1,2,1,16,16,16,1,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,2,1,4,4,8,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,2,2,2,4,1,1,1,1,1,1,1,1,1,1,4,4,4,16,4,2,4,4,1,1,4,4,4,4,4,1,1,1,1,2,1,1])
theorem col1344 : Tall.check dd1344 (yy1344.take 511) 5 plan1344 := by decide +kernel
theorem blockx1344w0 : Blocked dd1344 yy1344 5 511 := terminal smallY1344 (by decide +kernel) (Tall.checkSound smallD1344 _ col1344)
theorem thin1344 : Thin dd1344 yy1344 5 := finalRows smallY1344 blockx1344w0
theorem limit1344 : Span.Limit 12 5 Fast.src1344 := Span.submitDirect iso1344 Quick.cover1344 thin1344
#print axioms limit1344
def dd1345 : Bucket := Quick.dd1345
def yy1345 : Bucket := Quick.yy1345
theorem iso1345 : Span.HOK 12 Fast.src1345 dd1345 [] := by decide +kernel
theorem smallD1345 : Tall.Small dd1345 := by
  have a : dd1345.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1345 : Tall.Small yy1345 := by
  have a : yy1345.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1345 : Tall.Proof := (.done [4,8,4,4,4,4,8,8,8,8,8,4,4,4,1,1,1,4,4,12,4,4,4,4,8,4,8,4,4,4,8,4,4,4,2,2,1,3,1,2,1,4,4,4,4,4,2,16,2,8,2,4,1,4,2,8,4,4,4,8,8,8,8,8,4,8,8,4,8,2,4,1,4,1,1,4,1,16,16,16,4,1,4,1,4,16,8,1,2,2,4,4,1,4,2,8,2,2,2,2,4,2,2,4,4,4,8,2,8,2,1,2,2,2,4,2,2,1,1,2,2,2,2,16,1,2,8,8,8,8,2,2,2,2,8,2,2,2,2,1,2,1,3,1,1,1,2,8,2,2,2,2,2,2,1,2,1,2,8,8,1,3,2,1,2,1,2,1,1,8,2,1,2,2,2,2,2,2,1,1,1,2,8,8,8,8,2,1,2,2,1,2,1,1,1,2,1,1,1,2,1,1,1,1,4,4,4,4,1,1,2,8,16,8,2,1,1,1,4,4,4,4,4,4,4,4,2,2,16,4,16,4,2,16,2,2,4,4,16,4,16,16,2,4,1,2,2,4,2,1,2,2,1])
theorem col1345 : Tall.check dd1345 (yy1345.take 253) 5 plan1345 := by decide +kernel
theorem blockx1345w0 : Blocked dd1345 yy1345 5 253 := terminal smallY1345 (by decide +kernel) (Tall.checkSound smallD1345 _ col1345)
theorem thin1345 : Thin dd1345 yy1345 5 := finalRows smallY1345 blockx1345w0
theorem limit1345 : Span.Limit 12 5 Fast.src1345 := Span.submitDirect iso1345 Quick.cover1345 thin1345
#print axioms limit1345
def dd1346 : Bucket := Quick.dd1346
def yy1346 : Bucket := Quick.yy1346
theorem iso1346 : Span.HOK 12 Fast.src1346 dd1346 [] := by decide +kernel
theorem smallD1346 : Tall.Small dd1346 := by
  have a : dd1346.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1346 : Tall.Small yy1346 := by
  have a : yy1346.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1346 : Tall.Proof := (.done [4,16,8,2,2,2,1,4,4,4,8,4,4,4,4,4,4,1,1,8,1,4,1,4,1,1,1,1,1,4,8,4,4,4,1,2,4,4,2,1,1,4,16,4,4,4,8,4,8,1,4,4,4,4,4,4,4,4,4,8,8,8,8,8,8,16,8,8,4,4,1,16,2,10,8,16,2,2,2,2,2,2,8,8,8,2,16,16,4,2,8,2,2,2,2,2,4,4,16,4,4,8,2,2,2,2,2,16,16,16,16,16,2,2,2,2,1,4,2,2,2,2,2,2,2,2,2,8,2,16,2,2,16,2,2,2,2,2,2,2,2,2,1,2,4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,2,4,2,4,1,1,16,1,3,1,2,1,1,2,1,1,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,16,16,2,16,8,1,1,2,2,2,1,2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem col1346 : Tall.check dd1346 (yy1346.take 246) 5 plan1346 := by decide +kernel
theorem blockx1346w0 : Blocked dd1346 yy1346 5 246 := terminal smallY1346 (by decide +kernel) (Tall.checkSound smallD1346 _ col1346)
theorem thin1346 : Thin dd1346 yy1346 5 := finalRows smallY1346 blockx1346w0
theorem limit1346 : Span.Limit 12 5 Fast.src1346 := Span.submitDirect iso1346 Quick.cover1346 thin1346
#print axioms limit1346
def dd1347 : Bucket := Quick.dd1347
def yy1347 : Bucket := Quick.yy1347
theorem iso1347 : Span.HOK 12 Fast.src1347 dd1347 [] := by decide +kernel
theorem smallD1347 : Tall.Small dd1347 := by
  have a : dd1347.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1347 : Tall.Small yy1347 := by
  have a : yy1347.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1347 : Tall.Proof := (.done [2,8,2,4,4,4,8,4,2,2,1,1,2,2,2,2,2,2,2,2,4,1,2,4,4,2,8,4,4,4,4,4,4,4,1,4,2,2,2,2,2,8,4,4,4,2,8,4,2,4,1,4,4,4,4,1,4,4,4,4,1,4,4,4,4,2,2,1,8,2,8,8,8,8,1,1,1,8,8,8,8,10,2,8,8,8,2,4,2,2,4,2,1,8,2,8,8,8,8,8,2,8,8,4,4,8,8,8,8,4,2,1,2,2,2,2,2,8,2,8,4,4,1,4,1,2,1,1,1,8,2,2,2,4,1,2,4,8,8,4,4,2,2,1,1,1,1,1,2,1,1,1,4,2,2,2,4,1,4,1,1,8,8,8,4,1,1,1,8,8,1,1,8,1,1,1,8,8,1,1,1,2,10,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,1,2,2,2,2,2,2,1,1,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,4,2,2,1,2,2,2,4,1,1,4,1,2])
theorem col1347 : Tall.check dd1347 (yy1347.take 243) 5 plan1347 := by decide +kernel
theorem blockx1347w0 : Blocked dd1347 yy1347 5 243 := terminal smallY1347 (by decide +kernel) (Tall.checkSound smallD1347 _ col1347)
theorem thin1347 : Thin dd1347 yy1347 5 := finalRows smallY1347 blockx1347w0
theorem limit1347 : Span.Limit 12 5 Fast.src1347 := Span.submitDirect iso1347 Quick.cover1347 thin1347
#print axioms limit1347
def dd1348 : Bucket := Quick.dd1348
def yy1348 : Bucket := Quick.yy1348
theorem iso1348 : Span.HOK 12 Fast.src1348 dd1348 [] := by decide +kernel
theorem smallD1348 : Tall.Small dd1348 := by
  have a : dd1348.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1348 : Tall.Small yy1348 := by
  have a : yy1348.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1348 : Tall.Proof := (.done [1,8,1,1,8,8,1,1,4,1,1,1,1,1,4,1,1,1,16,4,16,1,1,1,16,1,1,4,1,1,2,2,2,4,2,1,1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,2,1,4,4,2,2,2,2,4,4,4,1,1,1,1,8,8,8,8,8,8,1,3,8,1,1,8,2,8,8,2,8,8,8,2,2,8,8,1,4,4,1,8,4,4,1,8,8,8,1,8,2,2,2,8,8,8,8,1,1,8,8,2,1,8,8,16,8,8,8,8,8,8,8,2,8,8,1,4,8,16,2,2,8,2,2,2,4,4,1,1,4,2,2,16,1,3,8,1,8,8,8,1,1,2,1,8,2,10,2,1,8,8,2,2,2,2,2,2,2,2,1,1,1,8,8,8,8,8,8,16,8,16,2,2,16,2,2,8,2,1,1,1,8,2,8,2,2,2,16,16,2,1,1,4,1,1,2,2,2,2,1,1,2,2,1,1,1,4,2,16,1,2,4,4,1,1,8,2,4,4,4,2,2,4,2,4,4,2,4,2,8,8,8])
theorem col1348 : Tall.check dd1348 (yy1348.take 272) 5 plan1348 := by decide +kernel
theorem blockx1348w0 : Blocked dd1348 yy1348 5 272 := terminal smallY1348 (by decide +kernel) (Tall.checkSound smallD1348 _ col1348)
theorem thin1348 : Thin dd1348 yy1348 5 := finalRows smallY1348 blockx1348w0
theorem limit1348 : Span.Limit 12 5 Fast.src1348 := Span.submitDirect iso1348 Quick.cover1348 thin1348
#print axioms limit1348
def dd1349 : Bucket := Quick.dd1349
def yy1349 : Bucket := Quick.yy1349
theorem iso1349 : Span.HOK 12 Fast.src1349 dd1349 [] := by decide +kernel
theorem smallD1349 : Tall.Small dd1349 := by
  have a : dd1349.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1349 : Tall.Small yy1349 := by
  have a : yy1349.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1349 : Tall.Proof := (.done [2,4,2,2,8,2,2,8,2,2,2,2,2,2,2,2,2,4,2,2,2,2,8,4,8,4,1,1,1,1,8,1,8,1,1,8,8,2,8,4,1,4,2,2,4,1,2,2,2,2,2,1,1,3,2,4,2,4,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,8,1,2,2,4,4,4,2,2,2,2,2,1,1,5,4,1,4,4,1,1,1,8,1,2,2,6,2,2,2,2,2,2,2,1,2,2,4,6,2,1,1,2,1,1,2,2,4,2,2,4,4,1,4,8,2,2,2,1,1,1,1,1,1,1,4,1,2,1,3,2,2,1,2,2,2,1,2,2,4,4,2,4,2,6,2,4,2,2,2,2,4,4,4,4,4,4,1,1,1,2,1,4,2,6,2,2,2,2,2,2,2,4,2,4,4,4,4,4,2,1,4,2,2,4,2,2,1,1,1,16,6,2,4,2,8,2,2,4,4,4,4,2,4,4,4,4,1,2,4,2,16,4,2,4,4,4,6,2,4,2,2,2,2,2,4,4,8,4,8,2,4,2,1,1,1,1,1,1,1,1,16,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,1,8,2,6,2,2,2,16,2,2,2,4,1,1,2,1,2,4,2,2,4,4,2,2,4,2,1,1,1,1,1,1,1,1,8,4,5,4,4,1,8,4,1,1,8,4,4,4,4,4,1,1,1,4,4,1,2,4,4])
theorem col1349 : Tall.check dd1349 (yy1349.take 380) 5 plan1349 := by decide +kernel
theorem blockx1349w0 : Blocked dd1349 yy1349 5 380 := terminal smallY1349 (by decide +kernel) (Tall.checkSound smallD1349 _ col1349)
theorem thin1349 : Thin dd1349 yy1349 5 := finalRows smallY1349 blockx1349w0
theorem limit1349 : Span.Limit 12 5 Fast.src1349 := Span.submitDirect iso1349 Quick.cover1349 thin1349
#print axioms limit1349
def dd1350 : Bucket := Quick.dd1350
def yy1350 : Bucket := Quick.yy1350
theorem iso1350 : Span.HOK 12 Fast.src1350 dd1350 [] := by decide +kernel
theorem smallD1350 : Tall.Small dd1350 := by
  have a : dd1350.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1350 : Tall.Small yy1350 := by
  have a : yy1350.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1350 : Tall.Proof := (.done [8,8,4,2,2,8,8,8,2,2,2,2,2,8,8,2,8,8,8,16,4,4,4,2,2,2,2,2,2,2,8,2,2,2,1,2,2,1,2,6,2,2,2,2,1,2,2,2,8,2,2,2,2,2,1,16,2,2,2,8,2,1,2,16,4,2,2,2,2,16,2,2,8,8,2,2,4,4,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,4,4,1,4,1,1,1,1,1,1,4,2,2,4,1,1,1,4,1,1,4,1,1,1,1,1,4,4,4,4,4,4,4,4,1,1,8,4,8,1,4,4,4,2,2,2,4,4,4,4,4,16,16,16,1,4,2,2,4,4,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,1,1,2,8,1,8,1,8,1,8,1,4,1,1,1,1,1,1,2,8,2,1,8,2,2,1,1,1,1,1,3,1,1,1,2,2,2,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,2,2,2,2,8,2,16,16,4,1,1,1,4,4,2,2,1,1,2])
theorem col1350 : Tall.check dd1350 (yy1350.take 277) 5 plan1350 := by decide +kernel
theorem blockx1350w0 : Blocked dd1350 yy1350 5 277 := terminal smallY1350 (by decide +kernel) (Tall.checkSound smallD1350 _ col1350)
theorem thin1350 : Thin dd1350 yy1350 5 := finalRows smallY1350 blockx1350w0
theorem limit1350 : Span.Limit 12 5 Fast.src1350 := Span.submitDirect iso1350 Quick.cover1350 thin1350
#print axioms limit1350
def dd1351 : Bucket := Quick.dd1351
def yy1351 : Bucket := Quick.yy1351
theorem iso1351 : Span.HOK 12 Fast.src1351 dd1351 [] := by decide +kernel
theorem smallD1351 : Tall.Small dd1351 := by
  have a : dd1351.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1351 : Tall.Small yy1351 := by
  have a : yy1351.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1351 : Tall.Proof := (.done [4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,8,2,2,8,2,2,4,4,4,2,2,4,2,2,2,4,4,4,4,1,1,1,1,1,1,1,2,4,2,1,4,1,1,1,1,16,1,3,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,2,1,4,1,4,4,8,4,4,4,16,8,8,8,1,1,1,1,1,9,1,1,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,1,8,8,8,8,1,1,1,8,1,8,2,16,2,2,1,2,2,4,2,2,2,16,4,4,1,1,1,4,4,4,1,2,2,2,8,8,4,1,1,8,16,1,8,4,8,4,4,4,4,4,4,2,1,1,1,1,8,1,1,8,4,1,8,1,1,1,1,1,1,16,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem col1351 : Tall.check dd1351 (yy1351.take 250) 5 plan1351 := by decide +kernel
theorem blockx1351w0 : Blocked dd1351 yy1351 5 250 := terminal smallY1351 (by decide +kernel) (Tall.checkSound smallD1351 _ col1351)
theorem thin1351 : Thin dd1351 yy1351 5 := finalRows smallY1351 blockx1351w0
theorem limit1351 : Span.Limit 12 5 Fast.src1351 := Span.submitDirect iso1351 Quick.cover1351 thin1351
#print axioms limit1351
end Ribbon
