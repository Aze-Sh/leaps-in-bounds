import Simples
import FamilyLists
import ScreenGroup113
import ScreenGroup114
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd907 : Bucket := Quick.dd907
def yy907 : Bucket := Quick.yy907
theorem iso907 : Span.HOK 12 Fast.src907 dd907 [] := by decide +kernel
theorem smallD907 : Tall.Small dd907 := by
  have a : dd907.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY907 : Tall.Small yy907 := by
  have a : yy907.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan907 : Tall.Proof := (.done [2,2,2,2,2,4,2,2,2,2,2,2,2,4,1,1,1,1,1,1,1,1,1,1,1,2,1,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,4,1,2,8,1,1,1,2,2,2,2,2,2,1,1,2,2,4,4,4,4,8,8,4,1,1,1,1,2,2,8,1,1,2,1,2,1,2,8,8,8,2,8,1,3,2,1,1,1,1,2,2,2,2,2,2,2,4,4,8,2,2,2,2,2,8,2,2,2,2,1,1,1,1,1,2,1,2,2,8,16,1,8,8,2,2,1,1,1,1,1,1,4,8,4,8,2,2,1,1,8,8,1,2,4,2,2,4,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,5,1,1,1,8,2,8,1,1,1,1,1,1,8,1,8,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,3,1,2,1,1,1,1,8,1,3,2,8,2,8,2,8,1,1,1,1,8,2,2,8,2,2,2,2,2,8,2,2,8,2,8,2,2,8,2,6,4,2,4,4,4,4,2,8,4,2,2,8,2,1,1,1,1,8,8,8,2,2,2,1,1,3,1,1,1,1,1,1,1,1,1,8,1,2,2,2,1,2,2,2,1,1])
theorem col907 : Tall.check dd907 (yy907.take 342) 5 plan907 := by decide +kernel
theorem blockx907w0 : Blocked dd907 yy907 5 342 := terminal smallY907 (by decide +kernel) (Tall.checkSound smallD907 _ col907)
theorem thin907 : Thin dd907 yy907 5 := finalRows smallY907 blockx907w0
theorem limit907 : Span.Limit 12 5 Fast.src907 := Span.submitDirect iso907 Quick.cover907 thin907
#print axioms limit907
def dd908 : Bucket := Quick.dd908
def yy908 : Bucket := Quick.yy908
theorem iso908 : Span.HOK 12 Fast.src908 dd908 [] := by decide +kernel
theorem smallD908 : Tall.Small dd908 := by
  have a : dd908.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY908 : Tall.Small yy908 := by
  have a : yy908.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan908 : Tall.Proof := (.done [1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,2,4,2,2,2,2,2,2,4,4,4,4,4,4,1,3,1,1,1,1,1,1,1,1,2,1,2,2,1,1,2,1,2,1,4,1,1,2,1,2,2,4,4,2,2,2,4,4,1,2,4,2,4,1,1,2,4,4,4,1,2,1,1,2,1,1,2,2,4,1,4,4,1,1,8,1,1,2,4,4,2,4,2,4,1,4])
theorem col908 : Tall.check dd908 (yy908.take 108) 5 plan908 := by decide +kernel
theorem blockx908w0 : Blocked dd908 yy908 5 108 := terminal smallY908 (by decide +kernel) (Tall.checkSound smallD908 _ col908)
theorem thin908 : Thin dd908 yy908 5 := finalRows smallY908 blockx908w0
theorem limit908 : Span.Limit 12 5 Fast.src908 := Span.submitDirect iso908 Quick.cover908 thin908
#print axioms limit908
def dd909 : Bucket := Quick.dd909
def yy909 : Bucket := Quick.yy909
theorem iso909 : Span.HOK 12 Fast.src909 dd909 [] := by decide +kernel
theorem smallD909 : Tall.Small dd909 := by
  have a : dd909.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY909 : Tall.Small yy909 := by
  have a : yy909.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan909 : Tall.Proof := (.done [2,2,2,2,2,2,4,2,2,2,2,8,2,2,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,4,4,4,4,2,8,8,2,2,2,8,1,1,1,1,1,1,1,1,1,1,1,8,1,1,4,4,8,4,8,8,8,2,8,4,4,4,4,4,2,8,2,8,2,4,4,8,2,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,4,4,4,4,4,2,4,4,2,4])
theorem col909 : Tall.check dd909 (yy909.take 102) 5 plan909 := by decide +kernel
theorem blockx909w0 : Blocked dd909 yy909 5 102 := terminal smallY909 (by decide +kernel) (Tall.checkSound smallD909 _ col909)
theorem thin909 : Thin dd909 yy909 5 := finalRows smallY909 blockx909w0
theorem limit909 : Span.Limit 12 5 Fast.src909 := Span.submitDirect iso909 Quick.cover909 thin909
#print axioms limit909
def dd910 : Bucket := Quick.dd910
def yy910 : Bucket := Quick.yy910
theorem iso910 : Span.HOK 12 Fast.src910 dd910 [] := by decide +kernel
theorem smallD910 : Tall.Small dd910 := by
  have a : dd910.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY910 : Tall.Small yy910 := by
  have a : yy910.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan910 : Tall.Proof := (.done [8,1,1,3,1,1,1,1,2,2,1,1,1,1,1,8,8,1,2,2,2,2,1,2,2,2,2,2,2,2,8,2,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,8,1,3,1,1,2,1,2,1,1,3,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,8,8,8,2,2,2,2,2,2,1,4,2,1,1,1,1,1,1,1,4,1,1,4,1,1,1,1,1,1,1,1,1,2,1,1,1,8,1,2,2,2,2,1,1,3,1,1,2,1,1,1,1,1,2,4,2,4,8,4,4,2,2,8,4,4,4,4,1,5,1,1,4,1,1,1,1,1,1,1,4,1,4,1,4,4,4,4,1,4,1,4,4,1,1,2,1,1,1,1,3,2,1,1,1,1,2,1,1,1,1,8,8,8,8,8,1,2,8,2,2,2,2,2,1,2,8,2,2,2,8,4,2,2,1,2,2,2,2,8,1,8,8,2,1,8,8,8,8,1,8,1,8,2,1,2,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,8,1,4,1,2,2,2,1,1,1,2])
theorem col910 : Tall.check dd910 (yy910.take 263) 5 plan910 := by decide +kernel
theorem blockx910w0 : Blocked dd910 yy910 5 263 := terminal smallY910 (by decide +kernel) (Tall.checkSound smallD910 _ col910)
theorem thin910 : Thin dd910 yy910 5 := finalRows smallY910 blockx910w0
theorem limit910 : Span.Limit 12 5 Fast.src910 := Span.submitDirect iso910 Quick.cover910 thin910
#print axioms limit910
def dd911 : Bucket := Quick.dd911
def yy911 : Bucket := Quick.yy911
theorem iso911 : Span.HOK 12 Fast.src911 dd911 [] := by decide +kernel
theorem smallD911 : Tall.Small dd911 := by
  have a : dd911.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY911 : Tall.Small yy911 := by
  have a : yy911.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan911 : Tall.Proof := (.done [4,1,1,1,4,1,4,1,1,4,1,1,1,1,1,4,1,1,1,1,4,4,4,4,4,2,1,2,2,2,2,1,1,1,2,2,1,1,1,1,4,8,12,4,4,4,4,4,4,4,4,4,1,1,2,4,4,1,4,1,1,1,1,1,1,1,8,2,8,1,1,1,1,2,8,2,2,8,8,2,8,8,4,2,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,8,1,1,2,1,1,4,4,4,4,2,4,4,4,4,2,1,1,8,4,4,4,8,2,2,2,2,2,2,1,4,1,8,1,1,4,1,1,1,8,4,4,4,1,1,1,1,4,4,2,4,4,4,4,4,4,2,1,4,4,4,4,2,2,2,2])
theorem col911 : Tall.check dd911 (yy911.take 168) 5 plan911 := by decide +kernel
theorem blockx911w0 : Blocked dd911 yy911 5 168 := terminal smallY911 (by decide +kernel) (Tall.checkSound smallD911 _ col911)
theorem thin911 : Thin dd911 yy911 5 := finalRows smallY911 blockx911w0
theorem limit911 : Span.Limit 12 5 Fast.src911 := Span.submitDirect iso911 Quick.cover911 thin911
#print axioms limit911
def dd912 : Bucket := Quick.dd912
def yy912 : Bucket := [44318943,33933407,42059871,42256479,35997791,103106655,170215519,69552223,203769951,136661087,101009503,168118367,201672799,44124255,77678687,102844511,169953375,203507807,109135967,176244831,209799263,44320863,111429727,77875295,103041119,170149983,203704415,109332575,176441439,209995871,111167583,168134751,176261215,176457823,103090271,170199135,203753567,111413343,101040223,109166687,109363295,103104607,170213471,203767903,111231071,111427679,36030495,44156959,44353567,103106591,170215455,203769887,111233055,111429663,170231839,103137311,111263775,111460383,111427791,203753807,202735951,34064463,42190927,42387535,176375887,103106639,170215503,203769935,78006351,109463631,111429711,176392271,109494351,177438799,203770127,109135991,176244855,209799287,177277047,77678903,111233079,44320983,202705239,203753815,87296343,154405207,204736855,103106647,170215511,203769943,111233111,111429719,203770135,44329159,111438023,77883591,103049415,109340871,111175879,111421639,111429831,111435975,111437895,177440839,111437959,109317723,209995355,176458331,109363803,8834139,10898523,78007387,69618779,75910235,77745243,77876315,42372187,77991003,109448283,111414363,75940955,78005339,109479003,34064475,42190939,42387547,176375899,103106651,170215515,203769947,78006363,109463643,111429723,176392283,109494363,10931227,78007323,78038043,77874891,111412939,111428299,68011211,70075595,101549259,101564619,111152971,111414091,111414859,1035339,9161803,9358411,70077515,78007371,203507595,103105419,170214283,203768715,203769483,103137931,70108299,111218443,170232587,103138059,16371,46144243,46729459,109055859,209864307,139999347,169359475,172505203,172067507,111233331,46778419,2911443,11300051,9202899,10775763,11037907,17607891,51162323,34385107,50638035,50900179,11283667,19672275,42740947,51129555,44313811,52702419,27798739,59256019,60828883,11291859,51154131,11298003,19686611,27813075,51160275,11299027,42756307,44329171,51161299,34457811,55150803,143928147,202648403,209988435,109448787,63083091,109494867,11299923,42773587,51162195,59288659,9358419,78007379,160076883,84853843,111437907,63481939,154937427,90974291,170215827,11299987,19704979,51162259,52735123,154936467,7194771,101256675,102829987,111218339,111218467,86576579,111414979,11300035,51162307,70077635,111438019,109135997,176244861,209799293,177291389,46254141,111233085,77876317,111414365,103106653,170215517,203769949,111233117,111429725,153392285,23384221,177422445,77679917,177439789,84329677,78005453,86394061,94520525,78007373,86426765,23515277,177293429,78007493,111438021,113249913,177422457,21402841,23467225,23469145,78007385,63081561,23499929,23512217,23515289,111218473,90445513,84853961,91014281,29497073,63047409,63050481,63442161,12984017,23469265,11300049,51162321,21925073,63482961,50933217,22654241,52014369,55160097,10895041,11956929,70677185,78017217,176458334,109363806,103106654,170215518,203769950,111233118,111429726,77882062,111428302,111435982,209988430,111437902,101533814,176965750,111438022,78007386,111437914,11298506,42733298,206318194,11300050,51162322,109317756,209995388,101541996,7174188,84853964,7159336,111233119,111216735,111233103,111233115,111217995]
theorem iso912 : Span.HOK 12 Fast.src912 dd912 [] := by decide +kernel
theorem smallD912 : Tall.Small dd912 := by
  have a : dd912.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY912 : Tall.Small yy912 := by
  have a : yy912.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan912 : Tall.Proof := (.done [8,1,8,8,1,9,3,1,3,1,1,1,1,8,16,16,8,2,8,8,2,8,24,16,8,2,16,8,8,16,8,2,8,8,8,2,2,8,8,8,8,8,2,2,8,8,16,8,8,8,2,2,8,8,2,8,8,8,16,2,16,1,8,8,8,1,1,1,16,16,16,8,16,8,2,2,2,2,2,2,2,8,2,2,16,16,2,8,2,2,8,8,2,8,10,2,2,2,2,2,8,2,2,8,2,4,2,2,8,1,1,17,1,1,16,1,4,16,4,4,16,16,8,1,8,8,8,1,1,1,16,8,8,8,8,1,1,16,8,8,8,1,1,1,1,8,8,4,1,4,1,1,1,16,8,8,16,1,8,1,8,2,8,4,4,4,2,8,2,2,2,8,2,8,1,3,2,1,1,4,12,4,4,4,4,1,4,4,4,4,4,4,4,1,4,1,1,1,4,1,2,2,4,1,4,8,2,2,4,8,8,2,4,4,4,2,16,4,16,2,4,1,1,2,1,1,4,4,1,1,2,2,4,2,4,4,1,4,1,2,2,2,2,2,8,2,1,1,1,1,1,8,8,1,1,2,16,8,16,16,16,16,1,16,1,2,1,16,2,8,1,1,1,1,4,1,1,1,8,1,4,1,4,4,8,4,1,1,1,4,1,4,4,4,4,4,1,1,1,1,8,8,16,16,16,16,16,16,8,16,2,16,2,2,16,1,2,16,4,2,1,4,8,8,2,1,16,1])
theorem col912 : Tall.check dd912 (yy912.take 328) 5 plan912 := by decide +kernel
theorem blockx912w1 : Blocked dd912 yy912 5 328 := terminal smallY912 (by decide +kernel) (Tall.checkSound smallD912 _ col912)
def pool912 : ℕ := 0x6a10d4b350a42d9a85213cd4210be6a1485f0369f14143b13300daf05860d686c642233e1a1039f061959a40ac6cd262615390a303bc8158cd946a4685a253262d1a91a31951890ec60d487635234273210ad38d48c19c6a442ce25231671a912178d4290bcc25485e512a42f18952178d0984bca848a5e253396090d9cb0416ce5820a63ec11a4d6908c66b4842b35a423092de11e45628853a334461959a20ac6cd10b30e6883187b4479019e23c212f11e1037887085bc4ad9891250ec4c92b20b649a843ca42cda132166c4990b34a4c8f0a316494c98b21661c590b30a6c851a536552680f26c00e7935234629299331552290ea166d08d293624692993134b44899a52644cd2532266941b1335527085a4a14d2d549a03685934275249293a6a4485d350a42eb095217544a90ba625485d352062e92913174d42907a2c1c83d548a03eb20521f550290fa681487d352346190b5330c61959860ac6cc3352076194a4370cd421e466a10ea331087d19824378c0db912693c249319256498c32b24c25959260ac6c93512a4c995b0a14d27850a63c8a8533523429943b114d31528a64a64c5304766298e22b14c61958a628cac5305636299a1b094c78524a66860e5364215a9b050ad4d12856a634988d3106e4698c32a34c548d1a628c68d305634698c32934c350c9a612c64d305632698c32334c15899a63a02cd31c4166986a0b34c64859a62a42cd318616698a30b34c25859a60ac2cd318456698c12b34c41959a630cacd3086566982a1b34c148d9a608c6cd3056366980b1b34c59390666a14933520c559a920e1cd43070e6858387364123399a003dcc59211e62c01af30001ff998970c2d44b16166a10f0b216e24598970a2d84a8d16c25438b512a1c598950e2d8428f164a64c4b216a625823b312c117989600fcc4b35207259a902d2cd401e9660dc0cb306c26590b5132c81b89966a442cb352036592911b2c94d88364a64c1b053660d9a1b016d50710b66a4485b343242d9299216d84a90b6a25485b312a42daa0d216c50d90b6283c85b103e42d9a1a116c94c88b6486c45b352062d9a18316c94c18b62868c5b252262d9289316c90c98b64264c5b253262d8299316c10d98b6684c25b542452db211196cd081cb66a46887549c4239a91a11cd48c18e6a448c735214639a81a31cd08d18e62468c725234639a91a31c548d18ec254917352242b9a85215d84a90aea254857312a42bb0d0255d26812ae534095761284abb054255c54891ae6a14837250a49baa4421dd90290eea814877340a43bb095243d527009e686c04f541c4279a91213cd0c909e4a6484f612a427a895213cc4a909ea83484f14364278a0f213c40f909ec15814f61284a79a91033cd49803e6a1c01f312e00fa896207cd48903e6a1481f612a40fa895207cc4a903e2a4c81f150e40f8897207cd4880be6a1405f612a02fa895017cc4a80be684c05f340e02f9817017cd4810bec25085f512842f9894217d50910bea81885f502c42f9a81217d90890bea84485f342242fb091217d44890be624485f252242f9a91217c54890bec81485f540a42f9a05217d84290bea21485f310a42f9285217c54290bec05485f502a42f9815217d04a90bec25485f212a42fa895217cc4a90be225485f142642f8a07217c40b90be2a440df
def bias912 : ℕ := 0xfffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffff9ffffffcfffffff7ffffffbffffffdffffffefffffff
theorem shaped912 : pool912 = values yy912 := by decide +kernel
theorem total912 : bias912 = high yy912 := by decide +kernel
theorem count912 : 333=yy912.length := by decide +kernel
def chartx912w0 : Bins := [labels 17 0x1470145013f012a0122011f011e010e00e400e100de00dd00c400b900ae00a800a3,labels 15 0x14601270126012501230121011d011c011b011a0118010200e200da00b3,labels 4 0xce005600550054]
theorem inspectx912w0 : compactInspect dd912 pool912 bias912 333 111216715 333 2 328 5 chartx912w0 := by decide +kernel
theorem blockx912w0 : Blocked dd912 yy912 5 333 := singleStep smallD912 smallY912 shaped912 total912 count912 inspectx912w0 blockx912w1
theorem thin912 : Thin dd912 yy912 5 := finalRows smallY912 blockx912w0
def omit912 : Bucket := []
def perm912 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,328,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,329,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,330,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,331,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,332,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327]
theorem choice912 : Span.exactList Quick.yy912 omit912 yy912 perm912 := by decide +kernel
theorem limit912 : Span.Limit 12 5 Fast.src912 := by
  apply Span.submit iso912 Quick.cover912 smallY912 choice912 thin912
  simp [omit912]
#print axioms limit912
def dd913 : Bucket := Quick.dd913
def yy913 : Bucket := Quick.yy913
theorem iso913 : Span.HOK 12 Fast.src913 dd913 [] := by decide +kernel
theorem smallD913 : Tall.Small dd913 := by
  have a : dd913.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY913 : Tall.Small yy913 := by
  have a : yy913.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan913 : Tall.Proof := (.done [1,2,2,4,4,4,1,4,4,4,2,4,4,4,4,2,4,2,2,2,4,4,4,4,4,4,4,2,2,2,4,2,1,5,1,1,1,4,1,1,1,5,1,1,1,4,1,1,1,1,1,1,5,1,4,4,4,1,1,1,1,1,1,1,1,4,12,4,4,4,4,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,1,1,2,4,4,4,4,1,8,1,4,4,4,4,8,4,4,2,8,4,4,8,4,8,4,8,4,4,4,4,1,1,4,12,4,1,1,4,1,1,8,4,4,4,4,4,4,4,1,1,1,4,1,1,1,1,4,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,1,2,2,2,1,4,4,4,4,4,4,8,2,4,2,2,4,4,2,2,8,8,4,1,8,8,8,2,2,2,4,8,2,8,8,2,8,8,8,1,4,4,4,1,1,1,1,1,1,4,16,16,1,1,9,1,1,1,1,1,1,1,1,1,9,1,1,1,1,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,8,4,4,4,4,4,4,4,4,4,4,4,4,4,2,8,8,8,4,4,1,16,1,8,4,1,4,1,1,1,1,1,1,1,1,1,2,16])
theorem col913 : Tall.check dd913 (yy913.take 293) 5 plan913 := by decide +kernel
theorem blockx913w0 : Blocked dd913 yy913 5 293 := terminal smallY913 (by decide +kernel) (Tall.checkSound smallD913 _ col913)
theorem thin913 : Thin dd913 yy913 5 := finalRows smallY913 blockx913w0
theorem limit913 : Span.Limit 12 5 Fast.src913 := Span.submitDirect iso913 Quick.cover913 thin913
#print axioms limit913
def dd914 : Bucket := Quick.dd914
def yy914 : Bucket := Quick.yy914
theorem iso914 : Span.HOK 12 Fast.src914 dd914 [] := by decide +kernel
theorem smallD914 : Tall.Small dd914 := by
  have a : dd914.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY914 : Tall.Small yy914 := by
  have a : yy914.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan914 : Tall.Proof := (.done [4,4,4,4,8,4,16,4,4,4,4,4,4,4,4,4,1,1,1,1,8,4,4,4,4,4,20,4,4,4,16,16,4,4,1,1,1,4,4,1,1,2,1,2,2,6,4,4,4,2,4,2,4,4,4,2,4,2,4,4,4,8,4,8,4,1,1,1,2,4,8,4,16,1,1,4,4,16,1,1,1,1,1,2,1,2,2,2,1,2,1,1,1,2,2,2,2,2,2,2,1,4,1,4,4,1,1,2,1,1,1,1,4,2,2,2,1,2,16,8,8,8,1,2,2,1,2,8,4,1,3,8,1,2,1,2,1,1,1,1,1,1,8,1,2,10,8,16,8,2,8,2,2,8,16,1,3,1,16,1,1,1,2,1,1,1,1,2,8,8,1,2,2,2,8,8,2,1,2,1,16,1,1,1,2,1,2,1])
theorem col914 : Tall.check dd914 (yy914.take 188) 5 plan914 := by decide +kernel
theorem blockx914w0 : Blocked dd914 yy914 5 188 := terminal smallY914 (by decide +kernel) (Tall.checkSound smallD914 _ col914)
theorem thin914 : Thin dd914 yy914 5 := finalRows smallY914 blockx914w0
theorem limit914 : Span.Limit 12 5 Fast.src914 := Span.submitDirect iso914 Quick.cover914 thin914
#print axioms limit914
def dd915 : Bucket := Quick.dd915
def yy915 : Bucket := Quick.yy915
theorem iso915 : Span.HOK 12 Fast.src915 dd915 [] := by decide +kernel
theorem smallD915 : Tall.Small dd915 := by
  have a : dd915.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY915 : Tall.Small yy915 := by
  have a : yy915.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan915 : Tall.Proof := (.done [8,4,8,8,8,8,8,8,8,1,1,1,3,1,1,2,1,1,1,2,2,1,1,3,2,1,1,16,1,16,2,2,2,1,1,2,16,1,8,8,1,3,1,4,2,2,2,4,1,1,1,1,1,2,4,4,4,4,4,2,4,1,1,1,16,1,2,16,16,1,1,16,4,1,1,1,4,1,1,8,8,1,4,1,1,1,1,1,2,1,1,2,2,1,8,1,1,1,8,2,1,4,2,4,16,4,2,1,1,2,16,1,4,1,2,1,8,4,8,16,2,2,8,8,2,16,16,8,8,4,1,1,1,2,4,2,2,2,1,2,2,1,1,4,1,8,1,4,4,4,4,4,4,4,4,1,1,2,1,2,2,2,2,2,4,2,1,2,1,1,1,4,2,2,2,2,2,1,2,1,2])
theorem col915 : Tall.check dd915 (yy915.take 181) 5 plan915 := by decide +kernel
theorem blockx915w0 : Blocked dd915 yy915 5 181 := terminal smallY915 (by decide +kernel) (Tall.checkSound smallD915 _ col915)
theorem thin915 : Thin dd915 yy915 5 := finalRows smallY915 blockx915w0
theorem limit915 : Span.Limit 12 5 Fast.src915 := Span.submitDirect iso915 Quick.cover915 thin915
#print axioms limit915
def dd916 : Bucket := Quick.dd916
def yy916 : Bucket := Quick.yy916
theorem iso916 : Span.HOK 12 Fast.src916 dd916 [] := by decide +kernel
theorem smallD916 : Tall.Small dd916 := by
  have a : dd916.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY916 : Tall.Small yy916 := by
  have a : yy916.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan916 : Tall.Proof := (.done [8,8,8,1,1,1,2,1,2,8,8,8,2,8,1,1,1,2,8,8,2,16,2,4,4,4,4,4,4,4,8,8,8,2,8,2,4,2,2,4,4,2,8,4,1,1,1,1,1,1,8,4,8,8,8,2,1,8,1,4,4,4,4,4,2,4,1,8,1,3,1,1,1,1,1,8,2,1,2,2,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,2,2,1,1,1,1,2,2,2,2,2,1,1,1,2,1,1,4,2,2,2,4,2,2,4,2,4,2,2,2,2,4,2,2,2,2,2,2,2,2,2,4,2,2,4,2,4,4,4,4,4,2,4,1,2,1,2,2,2,4,8,4,2,2,2,2,2,8,2,1,1,2,2,2,2,1,1,2,2,2,2,2,2,2,2,4,4,1,1,2,4,2,2,2,4,2,2,4,2,4,4,2,2,2,1,1,1,1,4,4,2,2,2,4,2,4,2])
theorem col916 : Tall.check dd916 (yy916.take 215) 5 plan916 := by decide +kernel
theorem blockx916w0 : Blocked dd916 yy916 5 215 := terminal smallY916 (by decide +kernel) (Tall.checkSound smallD916 _ col916)
theorem thin916 : Thin dd916 yy916 5 := finalRows smallY916 blockx916w0
theorem limit916 : Span.Limit 12 5 Fast.src916 := Span.submitDirect iso916 Quick.cover916 thin916
#print axioms limit916
def dd917 : Bucket := Quick.dd917
def yy917 : Bucket := Quick.yy917
theorem iso917 : Span.HOK 12 Fast.src917 dd917 [] := by decide +kernel
theorem smallD917 : Tall.Small dd917 := by
  have a : dd917.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY917 : Tall.Small yy917 := by
  have a : yy917.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan917 : Tall.Proof := (.done [4,4,1,4,4,4,4,4,4,4,4,1,16,4,4,1,3,1,4,1,1,1,1,1,1,2,1,1,1,1,4,1,3,1,2,1,1,1,1,2,2,1,2,1,1,4,1,4,4,4,1,1,1,1,1,1,4,4,4,4,4,1,4,1,8,4,8,8,8,1,8,2,2,2,2,16,2,2,2,2,2,2,2,2,1,16,2,4,4,4,4,1,2,2,8,2,8,2,2,8,16,16,1,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,3,2,2,2,2,2,3,1,2,1,2,3,2,2,3,1,1,1,9,1,16,1,2,1,1,1,2,1,1,2,1,1,1,2,2,1,2,2,2,1,16,1,2,2,2,2,2,8,2,2,2,1,2,2,1,1,1,2,2,1,1,1,1,1,1,1,1,16,1,1,1,1,16,1,1,1,1,1,2,1,2,16,1,1,8,8,2,1,1,1,1,1,1,1,8,16,1,1,1,1,16,4,4,4,4,4,4,4,1,1,4,1,1,1,2,2,2,16,1,16,1,2,2,1,1,2,2,1,4,1,1,1,8,1,8,8,1,2,1,2,2,2,2,1,1,2,2,2,1,8])
theorem col917 : Tall.check dd917 (yy917.take 269) 5 plan917 := by decide +kernel
theorem blockx917w0 : Blocked dd917 yy917 5 269 := terminal smallY917 (by decide +kernel) (Tall.checkSound smallD917 _ col917)
theorem thin917 : Thin dd917 yy917 5 := finalRows smallY917 blockx917w0
theorem limit917 : Span.Limit 12 5 Fast.src917 := Span.submitDirect iso917 Quick.cover917 thin917
#print axioms limit917
def dd918 : Bucket := Quick.dd918
def yy918 : Bucket := Quick.yy918
theorem iso918 : Span.HOK 12 Fast.src918 dd918 [] := by decide +kernel
theorem smallD918 : Tall.Small dd918 := by
  have a : dd918.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY918 : Tall.Small yy918 := by
  have a : yy918.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan918 : Tall.Proof := (.done [8,8,16,1,2,1,1,1,1,2,4,2,2,4,4,16,4,1,5,4,1,1,1,1,1,4,1,1,4,4,12,4,4,16,4,4,4,1,8,1,4,4,4,4,4,16,4,4,1,3,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,2,2,2,1,1,2,1,2,2,4,8,8,8,2,2,2,2,2,2,2,2,2,4,16,2,1,1,2,4,1,2,2,2,4,2,2,2,2,4,2,2,2,2,1,1,8,8,1,2,2,1,1,1,1,1,8,1,8,1,1,2,1,2,2,1,1,1,2,8,1,4,1,4,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,8,1,2,4,1,1,1,4,4,4,2,1,2,8,4,8,8,8,8,16,16,16,1,16,16,16,2,2,16,4,4,2,1,2,4,4,4,1,4,1,8,4,4,4,4,4,2,2,1,4,1,1,16,2,2,4,4,1,2,4,8])
theorem col918 : Tall.check dd918 (yy918.take 220) 5 plan918 := by decide +kernel
theorem blockx918w0 : Blocked dd918 yy918 5 220 := terminal smallY918 (by decide +kernel) (Tall.checkSound smallD918 _ col918)
theorem thin918 : Thin dd918 yy918 5 := finalRows smallY918 blockx918w0
theorem limit918 : Span.Limit 12 5 Fast.src918 := Span.submitDirect iso918 Quick.cover918 thin918
#print axioms limit918
end Ribbon
