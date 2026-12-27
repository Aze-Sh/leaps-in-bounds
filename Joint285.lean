import Simples
import FamilyLists
import ScreenGroup35
import ScreenGroup36
import ScreenGroup37
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd285 : Bucket := Quick.dd285
def yy285 : Bucket := Quick.yy285
theorem iso285 : Span.HOK 12 Fast.src285 dd285 [] := by decide +kernel
theorem smallD285 : Tall.Small dd285 := by
  have a : dd285.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY285 : Tall.Small yy285 := by
  have a : yy285.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan285 : Tall.Proof := (.done [16,4,2,16,16,1,4,4,4,16,16,2,16,1,2,16,16,16,16,4,4,4,1,1,16,8,1,3,1,1,1,1,1,1,1,2,2,1,1,16,16,2,2,8,8,8,1,2,8,8,8,8,1,4,1,16,4,16,16,2,2,4,1,4,16,16,1,3,1,1,1,1,1,1,2,1,1,1,1,1,1,16,1,1,1,3,1,2,2,16,1,1,1,1,1,1,1,2,1,1,16,1,4,16,4,20,4,4,4,4,4,8,4,4,4,4,8,2,16,1,1,4,1,1,1,1,4,4,1,1,1,1,2,8,8,4,4,2,2,1,1,2,2,2,1,2,2,1,2,4,2,16,8])
theorem col285 : Tall.check dd285 (yy285.take 153) 5 plan285 := by decide +kernel
theorem blockx285w0 : Blocked dd285 yy285 5 153 := terminal smallY285 (by decide +kernel) (Tall.checkSound smallD285 _ col285)
theorem thin285 : Thin dd285 yy285 5 := finalRows smallY285 blockx285w0
theorem limit285 : Span.Limit 12 5 Fast.src285 := Span.submitDirect iso285 Quick.cover285 thin285
#print axioms limit285
def dd286 : Bucket := Quick.dd286
def yy286 : Bucket := Quick.yy286
theorem iso286 : Span.HOK 12 Fast.src286 dd286 [] := by decide +kernel
theorem smallD286 : Tall.Small dd286 := by
  have a : dd286.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY286 : Tall.Small yy286 := by
  have a : yy286.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan286 : Tall.Proof := (.done [2,2,4,2,1,4,4,4,4,1,8,8,2,4,4,2,4,4,4,2,2,2,2,16,1,3,1,1,2,1,1,2,8,1,1,2,1,1,8,16,16,8,1,1,1,1,16,16,16,16,16,16,16,16,16,2,16,4,4,1,1,1,1,2,2,2,6,2,2,4,8,8,2,2,2,2,2,10,2,2,2,2,4,2,8,8,2,2,2,2,8,2,2,2,2,2,2,4,1,2,2,4,8,1,2,1,2,8,4,4,4,4,4,4,4,4,1,1,1,8,8,8,8,8,8,2,8,8,8,8,8,8,1,2,4,2,2,8,2,1,8,4,4,8,8,8,4,4,2,1,1,2,2,2,2,8,8,1])
theorem col286 : Tall.check dd286 (yy286.take 158) 5 plan286 := by decide +kernel
theorem blockx286w0 : Blocked dd286 yy286 5 158 := terminal smallY286 (by decide +kernel) (Tall.checkSound smallD286 _ col286)
theorem thin286 : Thin dd286 yy286 5 := finalRows smallY286 blockx286w0
theorem limit286 : Span.Limit 12 5 Fast.src286 := Span.submitDirect iso286 Quick.cover286 thin286
#print axioms limit286
def dd287 : Bucket := Quick.dd287
def yy287 : Bucket := [177751311,102372879,210244327,210505959,202003655,206181575,206197831,210523271,169366811,160176355,68973629,67925053,202126397,906301,1922109,135091261,68768829,202986557,135877693,201937981,202462269,68965437,202134589,202921021,135107645,202970173,76325949,210510909,202982461,210535485,68972605,202985533,177743133,68973597,202986525,160515373,68973613,202986541,93086765,93103149,93111341,105393269,206058613,139212917,208152693,76297397,143406261,202126517,209990837,210252981,135107765,210506933,210511029,210514101,1866805,10239029,13384757,13909045,1924149,47455285,68971573,47459381,113781813,68973621,210514997,202986549,203654357,204047573,204113109,208274645,208282709,202982805,69453461,210515093,208282773,84438373,59256165,92810597,109587813,84495717,62983525,113773925,113776229,65022565,86592101,65079909,113781861,160184421,210515109,92826917,10255397,93088805,69846725,86591173,86623429,208307397,153368697,202126521,135107769,17736889,68068537,84321465,84583609,84714681,84812985,92677305,93070521,160179385,210511033,85165241,151880889,202998969,84837561,151883961,84844729,1924153,84700217,25996345,93072441,1952825,17681465,18205753,26577977,1954873,202986553,84845625,92709945,93103161,20215865,151869497,20273209,153442361,137975865,153704505,154228793,137971097,153699737,154224025,204035225,84845737,93088809,26594345,157562993,93072561,84845745,160184497,161757361,162019505,161814705,65083953,86576593,86535569,86592913,20302993,86592961,43542286,210506470,10238566,68765638,168383898,172561818,172578074,151663530,17725794,84830562,84832610,86592450,206582908,1930300,68777020,68973628,202978364,202986556,26567980,210515124,1932340,50947940,84503908,20277860,65088100,93089060,7617144,20200056,23345784,157561464,85142648,157563000,85173432,84845752,1932344,26586168,20281400,50833752,53503896,20276632,27605680,161821360,161822896,86601104,210515125,210515121,1864765,68449341,68711485,68957245,202912829,68969533,26355385,68854969,85107897,68986041,85238969,1866809,68971577,85224505,10267705,26520633,68973625,84845753,84845721]
theorem iso287 : Span.HOK 12 Fast.src287 dd287 [] := by decide +kernel
theorem smallD287 : Tall.Small dd287 := by
  have a : dd287.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY287 : Tall.Small yy287 := by
  have a : yy287.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan287 : Tall.Proof := (.done [1,1,8,8,1,1,1,1,1,2,3,1,8,1,1,1,1,9,1,1,8,1,1,1,8,1,8,8,1,8,1,1,1,1,1,1,1,1,4,4,16,2,2,2,2,8,8,8,8,8,8,8,8,8,2,2,2,2,2,2,2,2,2,2,8,8,8,8,8,8,4,1,8,8,8,2,2,2,2,4,2,2,8,2,2,2,2,2,8,4,2,4,4,4,4,8,2,16,8,8,8,16,16,16,16,16,16,16,16,16,8,1,8,16,16,2,2,2,2,2,2,2,2,16,1,16,16,4,2,2,16,16,2,4,16,1,1,1,1,8,2,16,2,2,8,16,16,16,16,2,4,4,4,16,4,1,8,2,1,1,1,1,1,4,4,4,4,8,1,1,1,1,1,16,8,2,2,4,2,4,4,2,16,2,16,16,2,16,16,16,16,16,16,4,16,16,16,16,4])
theorem col287 : Tall.check dd287 (yy287.take 199) 5 plan287 := by decide +kernel
theorem blockx287w3 : Blocked dd287 yy287 5 199 := terminal smallY287 (by decide +kernel) (Tall.checkSound smallD287 _ col287)
def pool287 : ℕ := 0x287524c943a92e4838e872194ac3904e561c9451b0e4838d87201c7c3928a525c907292e4a25497241aa4b90c9135c907190f5830687a41c343d20c3a1e9051d0f4038e87ac8c34b16461a5a94a5b64134a71609a532b00d29d5804d59660660cf30307a95809abc1c0656b0e003af87050ea4b8289d25c2590e1e0a2658f096432780b21d3c04d0e9e00e874f058c6d241f0953204d5a990a12dac8309676400ebe1a3230d2d032aca58c19543c60c9a1e1071d0f0832e87801d743c6281a3e14a52f08a1ce2c450e69620873cb12428cea9492aa34a49159a504aacd10651f1813874ccc8c12e614c338714a5370426b99225294d9129436c894a437447c234629a518b14d41c58a690e2c5318716250ea4b12c61658a590e1c432b985258c6c292875254b0a552652628b32929459941ca2cca4c560e5252b0728395839492ac1c84d560e521ab07213478392c6521c961a90e4a1d4872c19543900eea1c865630e422b987210dcc3900ee61c9630b0e4319587250c6c3900eae1c943a82e521b217250e84b960cc25ca43612e4a270972c8c24b94c6125c963092e4b0c497250e24b9286525c942a92e4a0d497240ea4b9087525ca03652e581869729243879635426294a71314a528d8a429c6c52c636128271f094b10da4ac8c34a54c61c329b20b1947c214ca5294a651f015329b205994d901aca3c10d65284a6b29a20b594b105aca3882d6528436b2b1a89255918692a423c69560ca2cab1a891558d409aac2a84d5614c26ab08e1355832a86ac8c343520e3a1a9b20b0d45a8586a41c6c3516a0e1a807570d41a8786a0cc3c3504e1e1a8071f0d5918616ac8c24b56460a5aa03652d5910696ac8434b56061a5aa230d2d4918696ac6828754261c3ab120d1d4c9058ea58cc42d2c65216963190b5832a85a41c742d4c8a296b0655074838e83aa98251d60ca81e9071c0f5919087ac19443d646121e923290f5832287a80d943d60c2a1eb03150f4838a87ac11543d604aa1ea06550f5832a87a419543d406aa1e807550f401ba87ac0c343d2063a1e9071d0f531831c6a18551b6462a43b129511d894298ec0a54c76460873b2204b9cc342c1ea98450f
def bias287 : ℕ := 0x7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped287 : pool287 = values yy287 := by decide +kernel
theorem total287 : bias287 = high yy287 := by decide +kernel
theorem count287 : 220=yy287.length := by decide +kernel
def chartx287w2 : Bins := [labels 5 0xc000b200a6009b0048,labels 10 0x9e009a00980096005e005d005c005500540050]
theorem inspectx287w2 : compactInspect dd287 pool287 bias287 220 210515121 201 2 199 5 chartx287w2 := by decide +kernel
theorem blockx287w2 : Blocked dd287 yy287 5 201 := singleStep smallD287 smallY287 shaped287 total287 count287 inspectx287w2 blockx287w3
def chartx287w1 : Bins := [labels 26 0xb400b300b100b000a500a400a300a2009d009c005d0059005800570054005300520050004f004e004d004c004b000900030002,labels 12 0xc600c200c100c000a600a100a0009f009b0097008a0088,labels 11 0xb2009a0098009600950094005e005c005b00550048,labels 15 0x9e005f00560051004a0049004600450044004300420007000600050004]
theorem inspectx287w1 : compactInspect dd287 pool287 bias287 220 1057849 218 1 201 5 chartx287w1 := by decide +kernel
theorem blockx287w1 : Blocked dd287 yy287 5 218 := singleStep smallD287 smallY287 shaped287 total287 count287 inspectx287w1 blockx287w2
def chartx287w0 : Bins := [labels 9 0x9e009d0052005100500047004100230002,labels 7 0xb300b200950094008600550053]
theorem inspectx287w0 : compactInspect dd287 pool287 bias287 220 84845721 220 2 218 5 chartx287w0 := by decide +kernel
theorem blockx287w0 : Blocked dd287 yy287 5 220 := singleStep smallD287 smallY287 shaped287 total287 count287 inspectx287w0 blockx287w1
theorem thin287 : Thin dd287 yy287 5 := finalRows smallY287 blockx287w0
def omit287 : Bucket := []
def perm287 : Bucket := [0,1,2,3,4,5,6,7,8,9,201,10,11,202,203,204,12,205,13,14,15,16,17,18,19,20,21,22,23,24,25,206,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,199,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,207,97,98,99,218,100,101,208,102,209,210,103,211,104,105,106,107,108,109,110,111,112,113,114,212,115,213,116,214,215,117,216,118,119,120,121,122,217,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,219,139,140,141,142,143,200,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198]
theorem choice287 : Span.exactList Quick.yy287 omit287 yy287 perm287 := by decide +kernel
theorem limit287 : Span.Limit 12 5 Fast.src287 := by
  apply Span.submit iso287 Quick.cover287 smallY287 choice287 thin287
  simp [omit287]
#print axioms limit287
def dd288 : Bucket := Quick.dd288
def yy288 : Bucket := [208151071,206185671,121775431,185341511,23864903,141305415,153888327,122037319,122052743,12189947,204079739,137386555,208144955,145774651,202908523,206578539,206177131,203960939,208151147,144191915,80767275,146290731,146279027,145775155,103425251,170534115,204088547,19668579,23858787,153884259,185341539,187176547,141305443,27548259,144988771,153377379,153885283,1663917,135865261,135873453,152126381,152585133,1925805,3760941,6906669,7430957,137962285,141108013,141632301,206644013,208151341,137970477,141116205,141640493,208208685,68776237,72446253,202977581,206647597,202985773,206131501,206655789,208224557,1929773,5075501,5599789,139276845,72692269,205861421,202977837,206123565,206647853,139285037,208216621,72708141,22111117,22373005,208216845,170428021,137972277,208210485,68756453,135865317,202449893,202908645,135873509,168379365,168903653,202965989,101802469,202973669,202981861,1925861,202973925,101933285,6858597,3760997,137962341,141108069,141632357,137970533,185680741,187188069,208175973,208208741,36332901,72000869,101933413,139236965,168597093,172267109,185341541,7120485,141305445,141330021,139276901,105292901,103457893,185680805,23644965,74017061,23891493,185374245,139287077,22370853,23906853,23907365,202974149,206119877,206644165,208216901,3236841,3695593,3744745,135865321,137438185,3752937,137970665,135873513,136922089,137446377,137905129,137954281,137970153,881385,135082729,135090921,1925865,3760873,3957481,137962217,137970409,3761001,202974057,141632361,206644073,137970537,206209897,208208745,69824873,145314153,204034409,211898729,208212329,212025705,205861481,74003049,204026473,207696489,141308521,207893097,208155241,208212585,208216681,208220265,3761065,137962409,137970601,135092905,153897641,1929897,3766569,11106601,7436585,14776617,12089641,15235369,15759657,15292713,15296809,208228649,139287081,137976361,141122089,141646377,141318697,208220713,15300649,16021545,3761097,137962441,141108169,141632457,137970633,208216905,208220489,212029769,139287177,15300873,137962465,202974177,204022753,137970657,135092961,23862881,141334113,145316449,153901665,208220769,208217025,22111630,51471758,54617486,68756950,202974038,137963094,23891478,22357830,122037574,88435078,68846458,202015610,202933114,206209850,168374762,176755178,202974058,206119786,206644074,185680746,206209898,204026474,208216682,176763306,22203178,3968626,212011634,5154658,172267068,1926060,185680812,185353132,208216876,16016684,72708396,22373260,13096204,204047220,208241460,13215636,15312660,1926116,202974180,7120740,74031972,208216932,208241508,23907108,1926120,3761128,3957736,137962472,137970664,72721256,208216936,208220520,208220776,22399784,15300904,16021800,15312784,73966437,73999205,69903717,73966949,103425381,103440741,208216421,206644069,207692645,205861477,206123621,208216677,1663973,68772325,101278181,1663977,3761129,2712553,3760617,3761121,69822945,137962473,136913897,137896937,137961961,137962345,141108073,204022633,204026217,208154985,71921965,206123309,206123365,141111657,206123369,6912297,15300905,13203753,15284521,15298857,208220513,15300897,139276905,208220777,141111913,206123625,139277001,208220745,206054251,206185315,208151397,206119785,208151401,208216929,73999149,207692589,74015021,208216365,73999209,208216937,207692649,74002793,208220521,207696233,208216425,208216873,74017065,81881385,74019113,81883433,208220457,202973997,208216877,204022573,206119725,202974181,201925605,202974053,208216933,204022629,206119781,202974117,208216869]
theorem iso288 : Span.HOK 12 Fast.src288 dd288 [] := by decide +kernel
theorem smallD288 : Tall.Small dd288 := by
  have a : dd288.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY288 : Tall.Small yy288 := by
  have a : yy288.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan288 : Tall.Proof := (.done [1,4,4,8,8,8,8,4,4,2,2,16,2,16,1,1,2,2,2,1,2,2,2,16,2,2,2,2,2,2,2,2,2,16,16,16,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,8,1,1,1,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,4,1,8,1,8,8,8,1,4,1,8,8,8,8,8,8,8,4,4,8,1,8,1,4,8,8,1,8,4,2,1,1,4,1,1,1,1,1,1,3,2,2,1,2,1,1,1,1,16,1,1,1,1,1,1,1,2,1,1,2,1,1,16,1,16,1,16,2,1,1,2,2,2,2,8,1,1,1,1,1,16,16,1,1,1,16,16,16,16,16,16,1,1,16,16,16,16,16,1,2,16,1,1,2,1,1,2,2,16,16,16,2,2,2,2,16,8,8,16,16,8,2,1,1,1,1,2,8,4,4,4,4,2,2,2,2,1,2,1,1,1,2,2,2,2,1,4,8,2,2,8,1,1,1,1,1,1,1,4,8,16,8,8,1,1,1,8,8,8,8,1,1,2,1,1,1,1,2,2,16,2,16,8])
theorem col288 : Tall.check dd288 (yy288.take 281) 5 plan288 := by decide +kernel
theorem blockx288w9 : Blocked dd288 yy288 5 281 := terminal smallY288 (by decide +kernel) (Tall.checkSound smallD288 _ col288)
def pool288 : ℕ := 0x6349192b0648e9589246cac29236563491b2b0648d9581247cac1923e56249196b0a48cb58d2465ac19232d63498949385c4a48d2e2524e16929234b494b1a48ca58d242d2c61316963498b491a4c5a58c246d2c69236923491b4b1a484b48d2c25ac61232d2349196b1a48d858d046d2c49236963411b2b1288d8d89046d6c6932494269964b124c9a50d264d2c693269426993483a5e4858d262c20e971290749c948325e4a41d2f252069792962498b4a1a4c5a589262cac49312d224b896b1a0c5a585262d2c29236943491b4a0e48da507243d283823e941491f4a0e48fa4852d3c203963e101cb0f480a58fa4072c7d201963e9304b0f290658794032c7cac6922656249932b114c9958c246cac51236563490b298a98594c544aca468a56521552b291a48d948d146ca0e9a79007a3c9403a5e4a02ab9650c69326863498b431a48da08ab46d083943e841c91f400f18fa0072c7d001d63e80b6659231a60d918d246c8469a36403653b230648f9003ac7c80e9a714064d3ca31a60cd185306e80c7d50c0aab1c61155c4b01e8ca58c69232c58621d62c450eb003ac758a44963c02753b1328c29c80791ce4152cb2a54498d531a489a985264d4c4a836a588a1b531448da989246d4c19236a54488f52824c7a98950674c18837a60541bd106a0de8a8ad30c74625460aa93a305b238590724cacc19235620c92eb0d059638622cb1c151658e63491e0b1a4c985258b4c28a95a614364b3085b0798501ab5c283943e161491f0b0648f8507247c20e97909426ad44b28d45258d26292c69234941ca1e4a1c48f250d2479283923c901cb1e483d1e0a41d2f052c6932294362d14a1c568a50d2b4528395a29426ad14b1a544a41d2d2520e959290783c9483a1e4a4170f2520e17929038bc9482a5e4a4072f25201d72a94962554a0356aa5072875283923a901cb1d4b1a4c1a58d244d2c6912696341934b190c9a50d864d2c613269614993491a4c9a588a64d2ca3416963488b4b28545a5852a2d28a95169214b8b4b1a40da589506d2839436962891b4a1c48da583246d2039636941ca174a0e48ba4078c5d203962e900eb174a0354ba501a65d200d72e941ca0f4a0e40fa507087d283143e9414a1f4a0650fa507287d203943e941891f4a0648fa407247d203863e9018b1f4b1a48d158a2478ac4923c560c91e285b330942d9944a1555a25426ad12ac3258942d91c4a46969250b46592ac450e94c5548ca646a4654269932a1b219950d84cca06ca6655860b32a91259954192cca84c9665309b0b2912a9594454cacac69036563441b2aca10d9562286ca839436543891b2a1a48d9507246ca039636503453b2984d839583245ca01d62e560ca0f2b0648794c22c3cac1903e5508a1f2a8250f9503287cac1823e560891f2a0648f9483247cac690a3541ca51aa8a219d58d2461a155628d0a8b1c69155c0b58d2445a84d522d6289916b124c8b5832645ac45322d22a9916a134c8b40aae45a04d722d00eb916b1a504b58a2a25ac49512d60ca896b144c4b5832625a451712d20cb896b1a40cb50e2865a869432d41ca196b1a08cb58a2465a871232d4349196a0e48cb40e2c65a069632d01cb19680758ab5230875a91143ad40ca1d6a0648eb4032c75a92c1a634922d31a291698c348b4c686c26635940b31ac30598d2582cc616c0e630960f31b0a8938d45449c662a24e34582d19a2e029cd17070564d0692b44c18d5b1a089ad85064d6c4a036b62811b5b0608dad160b076c680a3b4182d1db0a809ec17401f674660873a31223a4b0991d0d84c8e16c26475860b239d08951d894498ec68221f
def bias288 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped288 : pool288 = values yy288 := by decide +kernel
theorem total288 : bias288 = high yy288 := by decide +kernel
theorem count288 : 364=yy288.length := by decide +kernel
def chartx288w8 : Bins := [labels 17 0x11801150103010000ff00f400f000e900e200de00dd00dc00cf00b300b200920010,labels 27 0xf800f500eb00d900d800d700d600d500c600c300c200c100c000bf0024002300220021001f001d001c001b00170016000d000b0009,labels 8 0xef00e800e700e6009d0097008a001e]
theorem inspectx288w8 : compactInspect dd288 pool288 bias288 364 69738853 288 2 281 5 chartx288w8 := by decide +kernel
theorem blockx288w8 : Blocked dd288 yy288 5 288 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w8 blockx288w9
def chartx288w7 : Bins := [labels 10 0xf500e600dd00dc00b900b30017000d000b0009,labels 4 0x118010000de00d0]
theorem inspectx288w7 : compactInspect dd288 pool288 bias288 364 205595237 293 2 288 5 chartx288w7 := by decide +kernel
theorem blockx288w7 : Blocked dd288 yy288 5 293 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w7 blockx288w8
def chartx288w6 : Bins := [labels 13 0x115010000f800f400e900e200d700c3007e007d00770010000d,labels 21 0x10b00f500f000e400e300d6009d007a0079006f006e006d0067004e001f001e001d001c001b00030000,labels 12 0xf600e800e700e60072006c002400170016000c000b000a]
theorem inspectx288w6 : compactInspect dd288 pool288 bias288 364 614881 302 2 293 5 chartx288w6 := by decide +kernel
theorem blockx288w6 : Blocked dd288 yy288 5 302 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w6 blockx288w7
def chartx288w5 : Bins := [labels 11 0x118010300e400e300e200df00de00dd00dc00080003,labels 15 0xf800f500f400d600cf007e007d007c007b007a00790021001c001b0017,labels 6 0x1150104010000ff00fa00e5]
theorem inspectx288w5 : compactInspect dd288 pool288 bias288 364 136847721 311 2 302 5 chartx288w5 := by decide +kernel
theorem blockx288w5 : Blocked dd288 yy288 5 311 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w5 blockx288w6
def chartx288w4 : Bins := [labels 16 0xff00e500e400e300e200de00dd00dc004c0008000700050004000200010000,labels 22 0xf600f500ef00e800e700e600b3008d0066004e002300220021001c00170016000d000c000b000a00090006,labels 8 0xfb00fa007e007d0079007200290003]
theorem inspectx288w4 : compactInspect dd288 pool288 bias288 364 4796705 323 2 311 5 chartx288w4 := by decide +kernel
theorem blockx288w4 : Blocked dd288 yy288 5 323 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w4 blockx288w5
def chartx288w3 : Bins := [labels 5 0xf600f500f400e2000d,labels 11 0x115010b00fd00fa00e5007e007d0079007700760008]
theorem inspectx288w3 : compactInspect dd288 pool288 bias288 364 139014729 329 2 323 5 chartx288w3 := by decide +kernel
theorem blockx288w3 : Blocked dd288 yy288 5 329 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w3 blockx288w4
def chartx288w2 : Bins := [labels 10 0x10000e200de00dc00d000b300b2007e00090008,labels 7 0xf500c0007a004f0017000d000b,labels 1 0xdd]
theorem inspectx288w2 : compactInspect dd288 pool288 bias288 364 206054241 335 2 329 5 chartx288w2 := by decide +kernel
theorem blockx288w2 : Blocked dd288 yy288 5 335 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w2 blockx288w3
def chartx288w1 : Bins := [labels 20 0xe300e2007a0075006f006e006d004e0024001f001e001d001b0008000700060005000400030001,labels 12 0xfb00f800f500e800e700d9006c00230022002100190017,labels 6 0x10300e600e1001a00180016]
theorem inspectx288w1 : compactInspect dd288 pool288 bias288 364 73474345 352 2 335 5 chartx288w1 := by decide +kernel
theorem blockx288w1 : Blocked dd288 yy288 5 352 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w1 blockx288w2
def chartx288w0 : Bins := [labels 9 0x117010000de00dd00dc00bb00b3000d0009,labels 18 0xf500e200d900d700d600c30024002300220021001f001e001d001c001b00170016000b,labels 1 0xc6]
theorem inspectx288w0 : compactInspect dd288 pool288 bias288 364 201925413 364 2 352 5 chartx288w0 := by decide +kernel
theorem blockx288w0 : Blocked dd288 yy288 5 364 := singleStep smallD288 smallY288 shaped288 total288 count288 inspectx288w0 blockx288w1
theorem thin288 : Thin dd288 yy288 5 := finalRows smallY288 blockx288w0
def omit288 : Bucket := []
def perm288 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,329,15,16,17,18,19,20,21,22,23,24,25,26,330,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,352,335,353,47,354,355,48,49,336,50,51,52,53,54,55,311,56,57,312,58,59,60,61,337,338,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,293,81,356,82,357,83,84,85,86,87,88,294,295,89,90,91,92,93,94,95,96,281,97,358,282,359,98,360,361,99,288,289,331,100,101,102,103,104,105,283,106,284,285,313,107,286,287,108,109,110,111,112,113,114,115,290,291,292,116,117,362,118,119,363,120,121,122,123,124,125,126,127,128,129,130,296,297,298,131,132,133,302,134,303,135,304,136,137,138,139,140,141,142,299,305,143,144,145,146,147,148,149,150,151,152,306,153,339,340,307,308,332,154,155,341,333,156,157,158,159,342,343,314,309,315,344,310,160,161,162,163,345,164,323,165,166,324,325,167,326,168,169,170,171,172,173,174,175,176,177,178,179,180,346,181,316,317,182,318,183,184,185,186,187,319,188,189,347,348,320,349,350,351,190,191,192,193,194,195,196,197,198,199,200,201,202,203,327,204,205,206,328,207,208,300,209,210,211,212,301,213,334,321,214,215,216,217,218,322,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280]
theorem choice288 : Span.exactList Quick.yy288 omit288 yy288 perm288 := by decide +kernel
theorem limit288 : Span.Limit 12 5 Fast.src288 := by
  apply Span.submit iso288 Quick.cover288 smallY288 choice288 thin288
  simp [omit288]
#print axioms limit288
def dd289 : Bucket := Quick.dd289
def yy289 : Bucket := Quick.yy289
theorem iso289 : Span.HOK 12 Fast.src289 dd289 [] := by decide +kernel
theorem smallD289 : Tall.Small dd289 := by
  have a : dd289.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY289 : Tall.Small yy289 := by
  have a : yy289.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan289 : Tall.Proof := (.done [8,8,4,4,4,4,8,8,8,2,4,2,8,2,2,2,4,4,4,4,4,1,4,4,1,8,2,1,2,2,8,16,8,8,1,1,4,4,8,8,4,8,8,8,8,1,2,10,2,2,2,1,1,1,2,2,1,3,1,1,2,2,2,16,2,1,2,2,10,2,2,2,2,2,1,2,2,1,1,2,2,8,2,1,8,24,8,8,8,8,1,1,8,4,1,1,4,8,8,8,1,8,2,1,16,16,1,2,2,2,2,16,8,1,1,8,1,8,4,8,1,1,2,16,16,16,2,10,2,16,2,8,2,2,1,1,1,1,2,2,2,16,16,2,16,2,2,2,2,8,4,4,1,1,2,1,1,2,18,2,16,16,16,16,1,2,2,16,2,16,1,8,1,1,4,1,16,1,2,8,4,1,4,1,1,1,1,1,1,1,1,4,8,2,8,8,1,1,2,2,8,2,2,8,8,8,8,8,2,2,1,16,16,2,1,8,4,1,4,1,5,1,1,1,4,1,4,1,1,1,1,1,16,16,16,16,16,1,8,1,8,1,1,16,1,1,2,1,1,16,2,2,8,1,2,16,2,1,1,1,4,16,2,2,2,2,2,1,2,4,2,2,2,2,1,2,8,4,16,2,16,2,2,1,1])
theorem col289 : Tall.check dd289 (yy289.take 285) 5 plan289 := by decide +kernel
theorem blockx289w0 : Blocked dd289 yy289 5 285 := terminal smallY289 (by decide +kernel) (Tall.checkSound smallD289 _ col289)
theorem thin289 : Thin dd289 yy289 5 := finalRows smallY289 blockx289w0
theorem limit289 : Span.Limit 12 5 Fast.src289 := Span.submitDirect iso289 Quick.cover289 thin289
#print axioms limit289
def dd290 : Bucket := Quick.dd290
def yy290 : Bucket := Quick.yy290
theorem iso290 : Span.HOK 12 Fast.src290 dd290 [] := by decide +kernel
theorem smallD290 : Tall.Small dd290 := by
  have a : dd290.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY290 : Tall.Small yy290 := by
  have a : yy290.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan290 : Tall.Proof := (.done [8,8,2,2,4,4,4,4,16,4,8,8,8,8,2,8,8,8,1,1,3,2,1,1,2,2,2,2,1,1,2,2,1,1,2,2,1,2,2,1,2,2,2,2,1,1,1,16,1,8,2,2,1,2,4,4,4,4,4,4,2,2,2,2,16,2,2,2,1,4,1,1,4,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,2,4,4,4,4,1,1,2,1,1,1,1,1,1,1,1,1,8,2,2,2,2,1,3,2,16,1,2,2,2,1,8,1,2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,4,1,1,1,1,1,4,16,1,8,8,8,4,8,8,1,4,8,8,8,1,4,2,2,1,1,1,8,1,1,4,1,1,1])
theorem col290 : Tall.check dd290 (yy290.take 180) 5 plan290 := by decide +kernel
theorem blockx290w0 : Blocked dd290 yy290 5 180 := terminal smallY290 (by decide +kernel) (Tall.checkSound smallD290 _ col290)
theorem thin290 : Thin dd290 yy290 5 := finalRows smallY290 blockx290w0
theorem limit290 : Span.Limit 12 5 Fast.src290 := Span.submitDirect iso290 Quick.cover290 thin290
#print axioms limit290
def dd291 : Bucket := Quick.dd291
def yy291 : Bucket := Quick.yy291
theorem iso291 : Span.HOK 12 Fast.src291 dd291 [] := by decide +kernel
theorem smallD291 : Tall.Small dd291 := by
  have a : dd291.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY291 : Tall.Small yy291 := by
  have a : yy291.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan291 : Tall.Proof := (.done [1,1,1,1,2,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,2,1,2,2,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,2,1,1,1,1,4,1,1,2,1,1,2,2,4,4,1,1,2,2,4,4,8,4,4,4,4,4,4,4])
theorem col291 : Tall.check dd291 (yy291.take 88) 5 plan291 := by decide +kernel
theorem blockx291w0 : Blocked dd291 yy291 5 88 := terminal smallY291 (by decide +kernel) (Tall.checkSound smallD291 _ col291)
theorem thin291 : Thin dd291 yy291 5 := finalRows smallY291 blockx291w0
theorem limit291 : Span.Limit 12 5 Fast.src291 := Span.submitDirect iso291 Quick.cover291 thin291
#print axioms limit291
def dd292 : Bucket := Quick.dd292
def yy292 : Bucket := Quick.yy292
theorem iso292 : Span.HOK 12 Fast.src292 dd292 [] := by decide +kernel
theorem smallD292 : Tall.Small dd292 := by
  have a : dd292.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY292 : Tall.Small yy292 := by
  have a : yy292.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan292 : Tall.Proof := (.done [8,4,8,2,8,8,2,8,8,8,8,8,8,8,1,2,2,2,2,2,8,2,8,1,1,1,8,8,2,2,2,2,2,8,8,8,8,1,1,1,1,8,4,8,4,2,10,8,2,2,2,2,2,8,2,2,8,8,8,8,8,8,8,4,2,8,2,2,2,2,1,1,1,2,2,2,4,2,2,2,2,2,2,2,1,4,8,2,8,2,8,8,4,8,4,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,8,1,1,3,1,1,2,1,2,1,1,1,1,2,1,2,2,4,2,1,1,1,1,1,1,1,2,4,2,2,2,2,2,2,1,3,2,2,1,1,2,2,2,1,2,1,2,1,1,2,2,2,4,2,2,2,4,1,2,1,1])
theorem col292 : Tall.check dd292 (yy292.take 187) 5 plan292 := by decide +kernel
theorem blockx292w0 : Blocked dd292 yy292 5 187 := terminal smallY292 (by decide +kernel) (Tall.checkSound smallD292 _ col292)
theorem thin292 : Thin dd292 yy292 5 := finalRows smallY292 blockx292w0
theorem limit292 : Span.Limit 12 5 Fast.src292 := Span.submitDirect iso292 Quick.cover292 thin292
#print axioms limit292
def dd293 : Bucket := Quick.dd293
def yy293 : Bucket := Quick.yy293
theorem iso293 : Span.HOK 12 Fast.src293 dd293 [] := by decide +kernel
theorem smallD293 : Tall.Small dd293 := by
  have a : dd293.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY293 : Tall.Small yy293 := by
  have a : yy293.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan293 : Tall.Proof := (.done [1,3,2,1,1,2,1,1,2,1,1,2,8,2,2,8,8,2,2,2,2,2,1,2,1,1,1,1,1,1,8,8,2,8,8,2,2,8,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,8,8,8,4,8,8,1,1,8,4,4,4,8,4,4,4,8,1,2,1,4,8,8,2,1,8,16,4,4,4,8,4,1,8,4,4,4,4,4,16,4,2,2,2,2,1,2,2,1,1,1,8,4,4,4])
theorem col293 : Tall.check dd293 (yy293.take 108) 5 plan293 := by decide +kernel
theorem blockx293w0 : Blocked dd293 yy293 5 108 := terminal smallY293 (by decide +kernel) (Tall.checkSound smallD293 _ col293)
theorem thin293 : Thin dd293 yy293 5 := finalRows smallY293 blockx293w0
theorem limit293 : Span.Limit 12 5 Fast.src293 := Span.submitDirect iso293 Quick.cover293 thin293
#print axioms limit293
def dd294 : Bucket := Quick.dd294
def yy294 : Bucket := Quick.yy294
theorem iso294 : Span.HOK 12 Fast.src294 dd294 [] := by decide +kernel
theorem smallD294 : Tall.Small dd294 := by
  have a : dd294.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY294 : Tall.Small yy294 := by
  have a : yy294.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan294 : Tall.Proof := (.done [1,8,1,1,2,8,1,1,4,4,4,4,4,8,1,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,4,4,2,2,8,1,1,8,1,1,16,1,1,1,1,8,1,4,1,8,8,8,1,16,8,10,2,16,8,8,2,2,2,8,1,1,8,1,1,2,1,1,1,3,1,2,8,8,8,2,2,8,1,2,1,1,2,2,2,2,8,2,1,2,1,1,8,1,8,1,1,1,5,1,1,1,1,1,1,1,1,1,8,1,1,4,1,8,8,8,1,1,8,1,8,8,1,2,2,2,2,4,2,2,2,2,2,2,16,2,2,2,2,2,4,2,4,1,1,1,1,1,2,2,4,4,2,16,2,1,16,2,1,1,8,16,2,1,2,2,2])
theorem col294 : Tall.check dd294 (yy294.take 186) 5 plan294 := by decide +kernel
theorem blockx294w0 : Blocked dd294 yy294 5 186 := terminal smallY294 (by decide +kernel) (Tall.checkSound smallD294 _ col294)
theorem thin294 : Thin dd294 yy294 5 := finalRows smallY294 blockx294w0
theorem limit294 : Span.Limit 12 5 Fast.src294 := Span.submitDirect iso294 Quick.cover294 thin294
#print axioms limit294
def dd295 : Bucket := Quick.dd295
def yy295 : Bucket := Quick.yy295
theorem iso295 : Span.HOK 12 Fast.src295 dd295 [] := by decide +kernel
theorem smallD295 : Tall.Small dd295 := by
  have a : dd295.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY295 : Tall.Small yy295 := by
  have a : yy295.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan295 : Tall.Proof := (.done [2,8,4,8,8,2,4,2,16,8,2,8,2,4,1,1,8,8,8,1,8,16,16,8,16,1,8,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,16,2,16,1,2,2,2,2,2,2,2,8,8,16,2,4,2,1,4,2,4,8,4,4,2,8,4,2,2,2,4,4,4,1,4,4])
theorem col295 : Tall.check dd295 (yy295.take 80) 5 plan295 := by decide +kernel
theorem blockx295w0 : Blocked dd295 yy295 5 80 := terminal smallY295 (by decide +kernel) (Tall.checkSound smallD295 _ col295)
theorem thin295 : Thin dd295 yy295 5 := finalRows smallY295 blockx295w0
theorem limit295 : Span.Limit 12 5 Fast.src295 := Span.submitDirect iso295 Quick.cover295 thin295
#print axioms limit295
def dd296 : Bucket := Quick.dd296
def yy296 : Bucket := Quick.yy296
theorem iso296 : Span.HOK 12 Fast.src296 dd296 [] := by decide +kernel
theorem smallD296 : Tall.Small dd296 := by
  have a : dd296.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY296 : Tall.Small yy296 := by
  have a : yy296.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan296 : Tall.Proof := (.done [1,2,1,1,4,1,2,1,1,1,4,1,1,4,2,1,2,1,1,2,2,2,1,8,2,2,4,4,8,2,1,1,1,1,1,3,1,1,1,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,8,2,2,1,1,2,4,8,2,2,1,4,4,1,1,1,1,1,1,2,1,1,2,2,2,2,2,1,1,8,4,4,4,8,2,2,2,2,2,2,2,2,2,2,4,4,4,1,1,1,1,4,1,4,1,1,8,1,1,8,1,3,1,1,1,1,1,1,1,1,1,1,8,1,8,1,1,2,1,1,2,2,1,8,1,8,8,8,4,1,1,1,1,1,1,1,1,1,8,1,1,4,4,8,4,4,8,8,1,1,1,1,1,1,4,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,8,2,2,2,2,8,2,4])
theorem col296 : Tall.check dd296 (yy296.take 193) 5 plan296 := by decide +kernel
theorem blockx296w0 : Blocked dd296 yy296 5 193 := terminal smallY296 (by decide +kernel) (Tall.checkSound smallD296 _ col296)
theorem thin296 : Thin dd296 yy296 5 := finalRows smallY296 blockx296w0
theorem limit296 : Span.Limit 12 5 Fast.src296 := Span.submitDirect iso296 Quick.cover296 thin296
#print axioms limit296
end Ribbon
