import Simples
import FamilyLists
import ScreenGroup94
import ScreenGroup95
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd752 : Bucket := Quick.dd752
def yy752 : Bucket := Quick.yy752
theorem iso752 : Span.HOK 12 Fast.src752 dd752 [] := by decide +kernel
theorem smallD752 : Tall.Small dd752 := by
  have a : dd752.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY752 : Tall.Small yy752 := by
  have a : yy752.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan752 : Tall.Proof := (.done [8,2,2,8,2,2,2,2,1,2,2,2,8,2,2,2,2,2,2,2,1,1,1,4,4,4,8,4,1,4,12,4,4,4,4,2,6,4,2,2,4,8,4,4,2,10,8,2,2,8,8,2,1,8,1,3,8,1,1,1,1,2,2,4,2,2,1,8,2,2,2,2,8,1,16,8,1,1,8,2,2,1,2,1,8,8,8,2,2,2,2,2,8,2,4,4,4,1,1,1,4,2,8,2,2,2,2,4,16,8,1,1,1,2,1,1,4,1,8,8,2,2,1,8,2,1,8,8,8,2,8,4,2,1,8,1,1,9,1,1,1,1,1,1,8,8,1,1,3,1,1,1,1,1,4,4,4,8,1,1,2,8,2,4,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,2,6,4,2,4,4,4,2,1,2,1,2,1,1,8,8,1,2,1,1,1,8,8,2,8,4,4,1,1,1,1,1,1,1,1,1,1,1,1,8,1,4,4,4,4,4,4,4,1,1,1,4,1,1,1,1,8,4,1,8,1,8,1,4,1,2,2,10,8,2,8,8,8,2,2,8,2,2,2,10,8,2,8,8,8,2,2,8,2,2,1,3,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,1,4,2,6,4,2,4,4,4,2,2,4,2,2,1,2,2,8,1,4,4])
theorem col752 : Tall.check dd752 (yy752.take 318) 5 plan752 := by decide +kernel
theorem blockx752w0 : Blocked dd752 yy752 5 318 := terminal smallY752 (by decide +kernel) (Tall.checkSound smallD752 _ col752)
theorem thin752 : Thin dd752 yy752 5 := finalRows smallY752 blockx752w0
theorem limit752 : Span.Limit 12 5 Fast.src752 := Span.submitDirect iso752 Quick.cover752 thin752
#print axioms limit752
def dd753 : Bucket := Quick.dd753
def yy753 : Bucket := Quick.yy753
theorem iso753 : Span.HOK 12 Fast.src753 dd753 [] := by decide +kernel
theorem smallD753 : Tall.Small dd753 := by
  have a : dd753.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY753 : Tall.Small yy753 := by
  have a : yy753.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan753 : Tall.Proof := (.done [1,2,2,4,2,1,1,2,1,1,2,2,4,8,2,1,16,1,4,2,4,1,1,1,1,3,2,2,2,8,1,8,1,1,1,1,1,8,2,1,2,2,2,2,8,2,8,1,2,1,1,4,4,4,4,8,4,2,2,2,2,4,2,2,1,1,1,1,1,4,4,4,4,4,1,4,4,4,1,2,2,4,4,2,2,2,2,4,4,4,4,8,1,8,8,8,8,8,8,2,4,8,4,4,1,2,8,2,8,8,8,8,8,8,8,8,8,8,8,2,2,1])
theorem col753 : Tall.check dd753 (yy753.take 122) 5 plan753 := by decide +kernel
theorem blockx753w0 : Blocked dd753 yy753 5 122 := terminal smallY753 (by decide +kernel) (Tall.checkSound smallD753 _ col753)
theorem thin753 : Thin dd753 yy753 5 := finalRows smallY753 blockx753w0
theorem limit753 : Span.Limit 12 5 Fast.src753 := Span.submitDirect iso753 Quick.cover753 thin753
#print axioms limit753
def dd754 : Bucket := Quick.dd754
def yy754 : Bucket := Quick.yy754
theorem iso754 : Span.HOK 12 Fast.src754 dd754 [] := by decide +kernel
theorem smallD754 : Tall.Small dd754 := by
  have a : dd754.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY754 : Tall.Small yy754 := by
  have a : yy754.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan754 : Tall.Proof := (.done [1,1,1,1,1,4,4,4,4,2,2,4,4,1,1,4,1,1,2,4,4,4,2,1,1,2,1,4,1,3,1,1,1,1,1,1,1,1,1,8,1,1,1,4,4,1,1,8,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,4,1,4,1,1,1,1,4,2,2,2,2,2,2,4,1,4,4,1,1,2,4,2,2,2,1,2,2,4,2,2,2,1,1,1,1,2,2,2,2,4,4,1,1,1,1,2,2,2,2,1,1,2,8,4,8,1,2,8,2,4,2,8,2,4,8,2,1,1,8,8,2,2,2,2,2,2,1,8,2])
theorem col754 : Tall.check dd754 (yy754.take 145) 5 plan754 := by decide +kernel
theorem blockx754w0 : Blocked dd754 yy754 5 145 := terminal smallY754 (by decide +kernel) (Tall.checkSound smallD754 _ col754)
theorem thin754 : Thin dd754 yy754 5 := finalRows smallY754 blockx754w0
theorem limit754 : Span.Limit 12 5 Fast.src754 := Span.submitDirect iso754 Quick.cover754 thin754
#print axioms limit754
def dd755 : Bucket := Quick.dd755
def yy755 : Bucket := Quick.yy755
theorem iso755 : Span.HOK 12 Fast.src755 dd755 [] := by decide +kernel
theorem smallD755 : Tall.Small dd755 := by
  have a : dd755.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY755 : Tall.Small yy755 := by
  have a : yy755.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan755 : Tall.Proof := (.done [4,16,1,1,2,1,1,4,12,4,4,4,4,4,12,4,4,8,4,4,4,4,4,8,4,4,4,4,4,1,1,2,1,1,1,1,4,4,4,4,4,12,4,4,4,4,4,4,4,1,4,4,4,4,4,4,16,1,1,4,4,4,4,4,4,1,1,4,1,1,2,4,2,2,8,4,4,2,8,1,4,4,8,8,4,1,1,1,4,8,4,1,3,1,1,1,1,1,1,1,1,1,1,1,2,4,4,4,2,1,4,2,2,2,8,1,2,1,1,8,2,4,4,4,4,4,4,1,2,1,16,1,1,4,16,4,4,8,4,4,4,4,1,8,8,8,4,4,8,4,4,4,2,8,2,16,2,16,16,4,4,2,2,1,4,1,1,1,2,2,8,2,2,16,16,16,2,2,2,2,2,8])
theorem col755 : Tall.check dd755 (yy755.take 182) 5 plan755 := by decide +kernel
theorem blockx755w0 : Blocked dd755 yy755 5 182 := terminal smallY755 (by decide +kernel) (Tall.checkSound smallD755 _ col755)
theorem thin755 : Thin dd755 yy755 5 := finalRows smallY755 blockx755w0
theorem limit755 : Span.Limit 12 5 Fast.src755 := Span.submitDirect iso755 Quick.cover755 thin755
#print axioms limit755
def dd756 : Bucket := Quick.dd756
def yy756 : Bucket := Quick.yy756
theorem iso756 : Span.HOK 12 Fast.src756 dd756 [] := by decide +kernel
theorem smallD756 : Tall.Small dd756 := by
  have a : dd756.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY756 : Tall.Small yy756 := by
  have a : yy756.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan756 : Tall.Proof := (.done [1,1,1,4,2,1,1,1,1,1,8,8,8,2,4,2,4,2,10,2,2,2,2,2,2,2,8,2,4,2,1,4,2,4,2,6,2,2,2,4,2,1,2,2,2,2,2,2,2,8,1,1,1,3,16,8,1,1,8,1,16,8,1,1,3,1,16,1,1,1,1,1,1,1,16,1,3,1,2,10,16,2,1,16,16,3,1,2,2,1,1,8,1,1,2,1,1,8,1,1,8,1,1,1,1,1,1,8,1,16,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,2,2,16,2,2,4,2,2,1,8,8,16,8,8,8,1,8,1,8,8,8,8,2,1,8,1,1,1,8,8,16,16,2,2,8,8,16,16,8,8,16,8,16,16,8,8,8,2,1,2,2,2,2,2,2,2,8,16,16,1,8,8,8,1,8,2,8,8,8,2,16,4,16,16,4,16,1,1,1,1,4,4,1,16,1,16,16,8,16,1,8,16,8,1,16,16,16,16,16,16,8,16,1,1,16,1,1,1,1,4,4,1,16,1,2,4,2,2,2,2,2,2,2,2,1,8,1,1,2,4,8,2,1,2,4,2,1,1,4,2,4,16,2,16,16,8,8,1,1,1,4,4,16,8,2,1,1,1,2,2,2,1,1,2,2,2,8,2,4,2,2,2,2,2,8,4,8,8,8,8,1])
theorem col756 : Tall.check dd756 (yy756.take 308) 5 plan756 := by decide +kernel
theorem blockx756w0 : Blocked dd756 yy756 5 308 := terminal smallY756 (by decide +kernel) (Tall.checkSound smallD756 _ col756)
theorem thin756 : Thin dd756 yy756 5 := finalRows smallY756 blockx756w0
theorem limit756 : Span.Limit 12 5 Fast.src756 := Span.submitDirect iso756 Quick.cover756 thin756
#print axioms limit756
def dd757 : Bucket := Quick.dd757
def yy757 : Bucket := Quick.yy757
theorem iso757 : Span.HOK 12 Fast.src757 dd757 [] := by decide +kernel
theorem smallD757 : Tall.Small dd757 := by
  have a : dd757.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY757 : Tall.Small yy757 := by
  have a : yy757.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan757 : Tall.Proof := (.done [2,1,1,2,1,1,3,1,1,1,16,1,16,1,16,1,1,16,1,16,4,2,4,16,8,2,2,2,16,1,1,1,1,4,1,1,1,4,1,4,2,1,1,8,16,2,8,1,1,8,8,16,1,16,16,16,1,8,8,8,2,2,2,2,2,4,2,4,4,2,4,4,4,1,4,4,2,2,2,2,8,2,2,2,2,16,2,8,1,1,2,2,1,2,1,1,1,4,1,3,1,1,1,1,2,1,16,16,1,2,1,1,1,1,1,1,4,4,4,4,4,2,4,2,2,2,2,2,2,1,2,8,8,4,4,4,4,8,2,4,4,2,2,2,2,2,1,4,1,2,4,4,1])
theorem col757 : Tall.check dd757 (yy757.take 153) 5 plan757 := by decide +kernel
theorem blockx757w0 : Blocked dd757 yy757 5 153 := terminal smallY757 (by decide +kernel) (Tall.checkSound smallD757 _ col757)
theorem thin757 : Thin dd757 yy757 5 := finalRows smallY757 blockx757w0
theorem limit757 : Span.Limit 12 5 Fast.src757 := Span.submitDirect iso757 Quick.cover757 thin757
#print axioms limit757
def dd758 : Bucket := Quick.dd758
def yy758 : Bucket := Quick.yy758
theorem iso758 : Span.HOK 12 Fast.src758 dd758 [] := by decide +kernel
theorem smallD758 : Tall.Small dd758 := by
  have a : dd758.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY758 : Tall.Small yy758 := by
  have a : yy758.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan758 : Tall.Proof := (.done [1,1,8,1,1,4,1,4,8,8,8,1,8,1,1,4,1,8,1,1,8,8,8,1,8,1,2,1,1,1,1,2,1,8,8,8,8,8,2,1,3,1,1,1,1,2,1,1,8,1,1,1,1,1,8,2,8,8,8,8,2,1,1,1,1,2,8,8,2,2,1,16,4,16,2,16,16,16,4,16,2,1,2,8,8,8,1,2,8,2,8,8,8,2,2,2,2,2,8,1,1,1,8,2,2,2,2,2,2,2,2,10,2,2,2,8,8,2,2,2,8,1,8,8,2,8,1,1,2,2,1,2,2,2,1,2,8,2,8,1,2,2,2,2,2,2,16,1,2,16,2,1,1,1,1,16,16,4,1,4,4,16,4,2,4,4,4,4,4,4,16,1,1,1,8,4,4,2,2,2,8,4,2,4,2,8,8,8,4,1])
theorem col758 : Tall.check dd758 (yy758.take 190) 5 plan758 := by decide +kernel
theorem blockx758w0 : Blocked dd758 yy758 5 190 := terminal smallY758 (by decide +kernel) (Tall.checkSound smallD758 _ col758)
theorem thin758 : Thin dd758 yy758 5 := finalRows smallY758 blockx758w0
theorem limit758 : Span.Limit 12 5 Fast.src758 := Span.submitDirect iso758 Quick.cover758 thin758
#print axioms limit758
def dd759 : Bucket := Quick.dd759
def yy759 : Bucket := Quick.yy759
theorem iso759 : Span.HOK 12 Fast.src759 dd759 [] := by decide +kernel
theorem smallD759 : Tall.Small dd759 := by
  have a : dd759.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY759 : Tall.Small yy759 := by
  have a : yy759.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan759 : Tall.Proof := (.done [8,8,8,8,8,16,8,16,16,8,8,16,2,2,2,1,8,16,8,4,8,2,1,16,8,16,2,2,2,4,4,4,1,1,3,1,1,1,1,1,1,1,2,1,1,1,2,1,1,16,8,1,3,2,2,1,1,2,8,1,1,1,1,16,8,8,16,16,16,8,2,2,8,8,8,8,8,1,1,2,4,4,4,16,16,16,16,4,1,4,8,4,4,16,16,1,8,2,8,8,1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,16,2,1,2,4,4,1,2,2,8,4,16,8,8,1,1,1,4,4,16,8,8,8,2,8,8,8,8,1,4,4,5,4,4,4,4,16,4,1,4,1,1,1,4,1,1,16,16,8,1,16,4,16,1,16,1,2,1,2,8,2,16,2,2,16,8,8,8,1,1,4,4,16,16,8,1,2,2,1,16,1,8,4,4,4,2,4,2,4,4,4,4,1,16,2,2,1,1,1,1,4,4,4,4,4,2,4,4,1,4,8,2,1,4])
theorem col759 : Tall.check dd759 (yy759.take 233) 5 plan759 := by decide +kernel
theorem blockx759w0 : Blocked dd759 yy759 5 233 := terminal smallY759 (by decide +kernel) (Tall.checkSound smallD759 _ col759)
theorem thin759 : Thin dd759 yy759 5 := finalRows smallY759 blockx759w0
theorem limit759 : Span.Limit 12 5 Fast.src759 := Span.submitDirect iso759 Quick.cover759 thin759
#print axioms limit759
def dd760 : Bucket := Quick.dd760
def yy760 : Bucket := Quick.yy760
theorem iso760 : Span.HOK 12 Fast.src760 dd760 [] := by decide +kernel
theorem smallD760 : Tall.Small dd760 := by
  have a : dd760.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY760 : Tall.Small yy760 := by
  have a : yy760.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan760 : Tall.Proof := (.done [2,1,2,2,2,2,1,2,1,2,4,4,1,4,2,1,2,4,8,2,2,8,1,8,8,8,8,2,2,2,2,2,2,2,4,2,2,2,2,4,1,2,1,4,4,4,1,1,1,1,1,1,1,1,1,1,1,2,4,2,2,1,2,2,2,2,4,4,1,1,1,2,2,1,4,4,1,1,4,4,1,4,1,1,1,1,1,1,4,1])
theorem col760 : Tall.check dd760 (yy760.take 90) 5 plan760 := by decide +kernel
theorem blockx760w0 : Blocked dd760 yy760 5 90 := terminal smallY760 (by decide +kernel) (Tall.checkSound smallD760 _ col760)
theorem thin760 : Thin dd760 yy760 5 := finalRows smallY760 blockx760w0
theorem limit760 : Span.Limit 12 5 Fast.src760 := Span.submitDirect iso760 Quick.cover760 thin760
#print axioms limit760
def dd761 : Bucket := Quick.dd761
def yy761 : Bucket := [204539663,153137463,154181943,91230615,154186007,24224023,91267351,91324695,94900647,96639111,204489947,74473819,204497243,206594395,70558811,203727963,204514395,74506331,105955739,74506523,136913771,136979307,69886315,204104043,136995179,202006891,203579755,203972971,204087659,204095851,204103787,136995627,204103979,204539723,204088139,140011851,202926411,206596427,204104011,74604875,74637387,101893515,202004107,204100747,204104459,74637579,204101131,154214771,20291699,153952371,161030259,153948339,87393363,91246995,51745171,156783251,56987923,24486163,153690979,204104035,30595587,89315843,96655875,139497053,204539725,204145485,74679565,156772469,156274261,206596441,137044841,204104041,137176681,88134046,90198430,22200734,89309598,72532382,85115294,88261022,89178526,74596766,89276830,91242910,89293214,22692510,155861662,156779166,21680286,84594846,88264862,204099742,155865246,155881630,22724766,85639326,89309342,90231070,74629406,89309470,91275550,22725150,85541774,85607310,21551502,84466062,88136078,23615886,86530446,90200462,22725006,85639566,89309582,85639950,87393550,23648526,86563086,90233102,91277582,151826614,153890998,153923638,22327702,24392086,89182614,91246998,72540566,74604950,89301398,89309590,5959830,22720662,155889814,156807318,22728854,85643414,89313430,24424726,91279638,24482070,74637590,24486166,94951462,91281670,3072122,153919610,70410714,151663322,136999130,151695578,84594906,204099802,68870362,204103898,85631194,85639386,74604890,21672538,155890266,139113050,151695962,155365978,155759194,155857498,155882074,155886170,3076186,6746202,7008346,155889754,153923674,74637402,72540570,74604954,89301402,89309594,139096730,155857562,155865754,155889818,74637594,155890202,111592474,203974890,153690986,204104042,86530506,155890250,11361354,137130226,151826674,153891058,153899250,3076210,153923698,87314898,85643474,155890258,153635068,23644284,86006236,84465884,86530268,84594908,204099804,85639388,90200412,91244892,22318684,155487836,156274268,24383068,24415324,23648348,86562908,90232924,91277404,88136092,90200476,89309596,90233116,91277596,86530508,87361356,85672844,151826676,153891060,6977652,7002228,21682292,23648372,22726772,7008372,155889780,153923700,84596948,204105940,85643476,91248980,74606932,22730836,85645396,74635348,89315412,91281492,91281684,56893016,155890264,176961248,89166231,24162583,156283159,24219927,91263255,89182611,55873939,24424723,91279635,24482067,55939347]
theorem iso761 : Span.HOK 12 Fast.src761 dd761 [] := by decide +kernel
theorem smallD761 : Tall.Small dd761 := by
  have a : dd761.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY761 : Tall.Small yy761 := by
  have a : yy761.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan761 : Tall.Proof := (.done [2,4,16,2,4,8,2,2,1,16,1,1,1,2,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,16,2,2,1,2,2,2,1,1,1,2,1,16,16,16,16,1,16,2,8,8,8,8,1,1,4,2,4,16,2,1,2,16,16,2,1,1,1,2,2,2,18,2,2,2,2,2,2,2,2,4,4,4,8,8,8,1,4,4,8,2,2,2,2,2,2,16,2,2,8,2,2,8,2,2,2,2,2,2,2,8,2,2,2,8,8,4,4,8,2,2,2,2,2,2,8,8,16,8,8,8,8,8,2,8,2,8,4,2,1,8,2,8,1,4,4,1,2,1,2,2,2,4,12,4,4,4,4,8,4,16,4,4,4,4,4,2,2,2,2,2,4,16,4,4,2,4,4,1,1,1,4,4,1,1,4,1,1,4,4,2,4,4,1,16,2,4,4,4,1,2,8,2,8,4,4,8,8,4,2,2,2,8,2,2,2,2,2,2,2,8,8,4,4,4,4,16,4,4,8,4,1,4,8,2,4,2,2,8,2,2,4,4,4])
theorem col761 : Tall.check dd761 (yy761.take 249) 5 plan761 := by decide +kernel
theorem blockx761w1 : Blocked dd761 yy761 5 249 := terminal smallY761 (by decide +kernel) (Tall.checkSound smallD761 _ col761)
def pool761 : ℕ := 0x1aac88985d6444cae1a226174b1131aa48c99543464cae1222e17191174a8588b85c2c45caa1232ea8c36e04a5592c0d907960ae1b228570d8542a96c2a11cb6150a35b0a815ad85423934aa15c16550a35a1a8c2a68d42856c6a24b2c1d129560e806af0740ad643a05a361d0295b0e806ad8740353c3a24b0c3d121961e851b438c29a83a614a16730ae19238560d91c2a960ce15816670a81b338570c85c2b06c2e14a361702d1b0b81748c5c0ba072e254239712891cb81548e5c2b824ae15816570a3581b8c2a50dc285686e14a16370a11b1b852059dc0b4643e24a123f129564a451ad0d229a28e924b2c1c805de0e492c50f249618792432c3c9058e1e40ad5c4a4a5592514a16729854c2d4929236a61434751a9b10692956434472e11a4a5584d25294a69294653484a729a2a960cd154a86688e4c334452e19a239702d24b2c16929560b406af05a033782d00bbc16929544b494a925a4a5192d2522c96928564b490ab25a425592d252ac96829564b4472615a28d606d146a8369854c1b441ae0da615286d142b436921561b482a70da485196d10c9876925940f402ee07a2b86c8316a360982eb422c472e1160bac88b15c344582e9622c552d09628d684b056b42592b1612c94ab0960ad584b016bc258aa5832c552a19623930cb114b8658ae0a32c550d1960ba18cb0552c659259606c92c30b6486585b15c32438ac1b21c528d90e0b46c8714d61438a35861c552c18e28d60c7056b0638ac0b31c528598e0b42cc715036638a11b31c148d98e28d21c714650e382b5843c570c11e2a9608f11cb0478ac1a23c552c09e28d604f056b0279295213c94a509e615284f150b4278a15a13c14ad09e4ac214f25290a782b4853c552819e2b820cf154906788e4833c550c19e2a160cf144b06788a5833c552c19e0a960cf15814678a81a33c82d266961530b4a0ac8da58a0d2b29508e554ac143a91ce1435856069ac31074d428472e970b680caa5b4061d2da0361530b1a4a48d8c2eb422636591134ac29498c56464cae0a32653584534968859a66481cd25a40e6135a07349890b9b0a9582c8e5c216c2a630b6152a45b0295a2cc258b16472e04b23930a5b0a9852d8a0d296c18694b42c34a5b0a88d2d8620e96c2a612b4153195b0a981ad85482d6c2a216b61430b5b08985ad814c2d682a616b61530b590a985ad05446d6829236b238708d9943066c8e1c0b6c30a45b612522d90d2916d8a0c2b6c30615b23830adb0c1136cb85310e5a811a72b8c08b95c2845c2e3422e930b1172b808cba4c284dd241626ec31070f
def bias761 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped761 : pool761 = values yy761 := by decide +kernel
theorem total761 : bias761 = high yy761 := by decide +kernel
theorem count761 : 260=yy761.length := by decide +kernel
def chartx761w0 : Bins := [labels 27 0xec00e300cd00cc00ca00c700c600bd00ba00b900b700b600990098009700940090006c005b0047003b0026001e001d001800170016,labels 25 0xe000de00b800720071006f00670066004600410040002c0024002200210020001f001c001b001a00190017001500140000,labels 7 0xf800f600e200df00d100bc0048]
theorem inspectx761w0 : compactInspect dd761 pool761 bias761 260 22057235 260 2 249 5 chartx761w0 := by decide +kernel
theorem blockx761w0 : Blocked dd761 yy761 5 260 := singleStep smallD761 smallY761 shaped761 total761 count761 inspectx761w0 blockx761w1
theorem thin761 : Thin dd761 yy761 5 := finalRows smallY761 blockx761w0
def omit761 : Bucket := []
def perm761 : Bucket := [0,1,2,249,3,250,4,251,252,253,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,254,53,54,255,55,256,257,258,259,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248]
theorem choice761 : Span.exactList Quick.yy761 omit761 yy761 perm761 := by decide +kernel
theorem limit761 : Span.Limit 12 5 Fast.src761 := by
  apply Span.submit iso761 Quick.cover761 smallY761 choice761 thin761
  simp [omit761]
#print axioms limit761
def dd762 : Bucket := Quick.dd762
def yy762 : Bucket := Quick.yy762
theorem iso762 : Span.HOK 12 Fast.src762 dd762 [] := by decide +kernel
theorem smallD762 : Tall.Small dd762 := by
  have a : dd762.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY762 : Tall.Small yy762 := by
  have a : yy762.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan762 : Tall.Proof := (.done [4,4,4,6,2,2,4,2,2,2,4,2,4,4,4,2,2,4,4,2,2,16,8,4,2,4,4,4,8,4,16,4,8,8,8,2,1,1,8,8,1,1,4,2,2,4,1,2,2,2,8,1,8,1,3,1,1,1,2,2,1,1,8,1,1,1,2,8,1,1,2,8,1,1,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,4,8,8,8,1,8,2,2,8,4,8,8,8,8,8,8,8,8,2,1,1,1,8,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,1,4,1,4,8,4,2,2,2,1,1,1,1,8,8])
theorem col762 : Tall.check dd762 (yy762.take 154) 5 plan762 := by decide +kernel
theorem blockx762w0 : Blocked dd762 yy762 5 154 := terminal smallY762 (by decide +kernel) (Tall.checkSound smallD762 _ col762)
theorem thin762 : Thin dd762 yy762 5 := finalRows smallY762 blockx762w0
theorem limit762 : Span.Limit 12 5 Fast.src762 := Span.submitDirect iso762 Quick.cover762 thin762
#print axioms limit762
def dd763 : Bucket := Quick.dd763
def yy763 : Bucket := [45127207,171479591,45319239,159914331,62953003,159947307,160703819,63182411,151689995,160045835,160078347,204016435,108040867,154183459,61904419,53715523,62038595,62103619,46192173,168208941,13816877,43177005,47240237,75528013,113268301,109343309,109367885,109371981,209869581,2804533,136989493,137005877,7521589,170281525,40948789,47240741,108025381,11196965,170306085,45274149,206068057,63227433,160078377,59954217,59037257,63198793,63231497,56677937,204760465,62050849,62051361,60966174,18917230,50382702,52463470,60819310,52470638,153134446,177227118,154174830,170952046,61867374,41997934,50386542,27301486,44078702,52467310,58758766,60851822,58774126,60854894,61899886,153134894,52479790,60835630,27317806,60868142,28365870,59823150,61916206,61919278,27277134,50386766,58742606,52467534,60830542,58775118,111432334,77625102,94385934,52483854,94394126,111171342,111178510,52613902,60969742,111436558,51565838,52614414,28464398,59921678,53661966,62017806,170291726,111440398,61002254,59954190,62047246,62050318,36194230,137905590,170411446,171443638,171458998,171459766,170411830,59265878,44586774,59266838,60839702,62079254,18401126,51922790,59262822,59787110,61867878,25744998,42522214,59266662,44602982,59283046,60855910,59819622,61900390,59298406,59298918,103303078,3724966,35182246,44586662,103306918,111171238,37275302,51955494,171476774,51959334,28366374,61888038,61904422,61916710,50911046,59266886,51955526,59299398,103307142,51959558,53662470,62018310,62050822,170412474,170413370,73954586,42487658,44568426,59248490,60821354,50906986,137899370,169364842,176704874,177229162,171445610,61869418,140010858,137930090,152610154,154183018,171485546,137931114,170436970,170961258,171452778,42522218,50910826,44602986,59283050,60855914,59298410,140272746,171485290,171461034,44584746,170413866,176705322,171461930,7922986,171485482,176967210,44619306,29939242,56677930,61920298,50911050,59266890,140272970,171485514,59299402,63198794,176967434,53662986,62018826,7828490,62051338,36196274,101271474,103303090,103304114,37244338,137907634,169364914,170413490,170937778,171445682,171460018,171461042,171461810,170413874,103368498,171461938,74012210,171462034,7959826,61869922,37244834,171462050,51959458,171462434,170020156,23250236,52610364,56673596,56677436,56677660,60821356,177229164,61869420,62936684,60855916,36088492,36096684,36102828,170305708,45239596,62000428,53658924,62014764,170306092,45274156,59954220,61002796,61920300,62018604,62047276,62050348,94385996,111440524,62018828,52595572,53643636,171477364,36196276,37244340,137907636,169364916,170413492,170937780,171445684,171460020,171461044,171461812,170413876,171461940,53658932,171462036,61869924,51955556,53644132,61999972,62000484,62032484,37244836,171462052,171462436,62051364,171485544,62051368,140324240,35178342,37259110,51954534,171476326,51955050,171476330,37267818,169388394,171477354,171483498,51955554,171485538,50906982,50910822,51955302,59295334,51430766,53511534,51955558,51431270,51939174,53512038,51955046,62969385,61920801,58775086,59299430,58775142,59299366,59823654,59299370,60872234,62969386,59299426,61920802,58775148,62969388,59299428,59299432,39900725,40949285,45143589,45273637,108057125,44095022,52483630,60871214,36230822,37278374,103338662,103862950,44619302,60872230,61919782,56677932,60872236,61002284,56677940,37279396,61920804,62050852,40933027,108009123,37246630,45110950,103831206,37263014,37279394,53532322,61888162,53646606,62034988,20108558,28496910,28496940,62051372,53662764,53662988,62051340,58738542,59786606,160449902,25220718,58775150,58742382,58771054,58774638,59819118,59262826,25745002,59299434,58775146,29906538,59266666,62936682,59295338,63194730,59298922,171460022,169362870,171462066,171462068,171462064,45143086,53531694,53662990,45274126,53662734,37279398,36755110,37278886,37279270,61920806,45143590,53532198,61920294,37279366,61920774,62051334,60839198,60855918,60823150,60855406,60872238,60839470,60855854,61920302,60871726,61887534,61903918,60823374,60855886,60839694,62018830,60970254,62002446,60872206,62051342,61002766,61920270,62018574,62034958,53527854,61883694,36885774,53531918,45241614,53630222,61887758,53658894,62014734,37242294,170935734,171459894,171459990,61887766,45303062,62014742,37242790,103827366,171460006,37275430,53528358,171460390,61884198,37246854,103831430,37279494,53532422,61888262,53662982,62018822]
theorem iso763 : Span.HOK 12 Fast.src763 dd763 [] := by decide +kernel
theorem smallD763 : Tall.Small dd763 := by
  have a : dd763.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY763 : Tall.Small yy763 := by
  have a : yy763.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan763 : Tall.Proof := (.done [4,8,4,2,4,2,8,4,2,2,2,2,1,1,4,1,4,1,4,1,4,4,4,2,4,4,4,4,2,2,16,2,1,1,4,4,4,2,1,4,2,1,2,4,4,4,4,4,8,4,4,4,1,4,4,4,16,16,4,16,1,4,4,4,2,2,2,4,4,4,2,4,1,4,4,4,4,4,4,4,4,2,4,4,2,2,4,4,2,4,4,2,2,2,4,4,16,4,4,4,4,4,4,2,4,4,4,4,4,16,8,16,8,16,8,16,2,2,2,4,16,16,16,2,4,4,4,4,4,4,4,4,4,4,4,4,16,16,16,4,16,4,1,16,8,4,4,4,4,4,2,2,16,4,16,4,4,4,4,16,8,16,2,2,16,2,2,8,1,8,1,8,1,8,8,8,8,24,8,8,8,8,2,2,2,2,2,2,8,8,1,4,8,2,1,1,8,2,4,4,4,4,2,2,8,8,4,4,2,4,8,1,4,16,16,16,16,1,8,8,16,1,8,8,16,1,16,16,1,16,8,8,4,1,1,4,1,8,1,16,16,4,4,4,1,1,4,4,1,16,1,1,1,1,8,4,1,4,4,4,4,4,4,4,2,4,4,2,1,8,16,16,8,8,16,8,8,8,16,8,16,8,1,8,4,16,1,1,1,4,16,8,8,4,8,4,1])
theorem col763 : Tall.check dd763 (yy763.take 297) 5 plan763 := by decide +kernel
theorem blockx763w14 : Blocked dd763 yy763 5 297 := terminal smallY763 (by decide +kernel) (Tall.checkSound smallD763 _ col763)
def pool763 : ℕ := 0x3b255061996a830ec15c18661ae0c238d7063182bc308e15e187608e4ca384726198639308e31c994708b4c63047a611c23d30ec914585668a2c3b0551651c22cb28e114d94608b6c23845b61d922870ccb1438760aa1c332550e1592a870cc35438465aa1c3b0452e19862970eca5038764a81c3b0d40e1d16a070ecb5038741ac1c3b2150e1d12a870ec95438740ae1c3a0964e1d00ba70ec250b8760a85c3a0d42e1d86a170e8258b8740ac5c3a0d62e1d04a370e8059b87412cdc3a0551e1d96a030ec35818471ad0c3b0d4261986b130ac35898761ac4c238d62611c6a5308c35a98471ad4c332d40e1596a070ccb5438661a85c2b0d42e51c26d828e136d14709b64a1845b651c22db0e2351a87888cd4388c66a1e02b350e2159a8390acd4380d66a1c46b35062359a87108ed4390c46e1c06a370e0319b8700acdc380d66e0c06b37264115b87208adc380476e1d96a060ccb5430665a8583b2d42c0d96a1606cb5038265aa1c3b2942c1994a870ec15a88661ad44238d6a211c4b5318c15a98560ad4c23856a63380b5189c25a8c765a4483b0d62411c6b520d8358d0745a4583a0d62c1b06b160ec34898741ac4c2a8d626318695318a34a98471a54c228d6a61d069170c8358b8541ac5c670d22515969128ac358944e1ac4a260d6351c46b340e235990781ac58380d66c1d86b110e235988781ac543a0d62a1c46b150e435898711ac4c380d6661c46b330e0358b8761ac423c0d62918c62b30cc21d986310ecc310c76618c63b30cc215b86218adc388c66618c63330c2359986118ecca38a96218c63b128e285a947112d4a18a96a11c54b528e215a86318ad4a38856618c61b308e21d984318ecc85d2d901d96a1428e2a5a0765a848a384f2451c26d208e13e9076514c83b20d641d905b20cca2d906318ec83b00f6451c26ca0ccb14d14709a68a284f3451c265a28e126d14708b68a380db451826da28a136d14309b688384db411c26da08a13ed147112e8332897419145ba0ec95430d48e5185a0374c1d968160ecb10b0764a8583b0d42c1d16a160e4b50b0565a858a26aa2c1d922960ccb14b07641a582b24d2c5135456089b8ab044d9558226aaac1d04b360f0159b07601ad8a904d6c1d007b60d8354706c1a878360c53c191629e058b14f14449a78a384f2218c6b5128e136884709f443b00f6203cba8928e136488d2ac64a384d32314a39928a13cc94709964a3849b251c22d928e036c94609b64a284db250c26d920e136c84709b646284bb231423d918251ec84509f643b2d40a03bba050ec95428665aa14a8c4f0a1e22b250e235929471529485c654a1c42ba50c235d28761a854360d62a0e46b150aa358a95189c54a38a92a03c729528e134a95109e54a284f2a154279528e126a947150d485c646a1c469350e8259a87112cd42a8966a1846b350a2359a947052d4a30a96a51454b520e2a5a947152d4930a56a48c52b520e295a90b0cad43b00d6a51c06b52a4135a95109ad4a184d6a41c16b50c231da87401ed43880f6a15407b50a213da88d0ea34a284d3a51424dd0ecb4818764a60c332d30618c6b8318a15e18711ac8c318c7461c42ba30c235d187618c4c3b096261d82b1306c35898631ac4ca38872618c639308e31a98d40ad4c62856a61542b5308635a98071ad4c62847a61c46a330e2349987610ccc390c6661d04b330e2259985512ccc38856661446b33062359987600ecc39047661c423b30c611d982318ecc3b341161d02b8b0e215c58550ae2c3885356514239b28e112d9470836ca3805b651422db20e116d84508f6c3b2d00e1d962070e4b5038745a41c6a4720e51339070ec94438665a21c392550e0d92a870c8b5438625aa1c6a4630e1d129870c8b4c38d40e61c6a0570e2d02b870c835c38b406e1c4a0770e35229470e035938740669c320974e1c02ba70c035d383406e9c3b0d02e1d862170e4350b8361a85c3a0c62e0d06b170e811cb86418e5c920a72e1d842370e8249b8701a4dc3a0866e1c04b370c8259b85412cdc1a0966e1806b370a0359b87600adca30856e49842b72a4115b92414adc320a36e1d003b70c821db86018edc120a76e1d1228f0ecb5084765a442c3465911b06b188f135824788ac92384d6491c96a14a62a68a47898c52c4859591596a12a89aa894155b44a67056251686b1289c350d544c946a072c535415459aa0a92cd4055966ac825b0d34271269a134934d08e49a6c0564d2403ba68b4350b4525a85a0d2d42d50355168b0358b476740863b2a243199d1218ec2588d2614e4667092a36148599a62a682d314361690a9b0b1e20b25a650952d31134563c0962b4c40cad8ace111d471244e2b09627
def bias763 : ℕ := 0xfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffeffffffe7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffcfffffff7ffffffbffffff9ffffffefffffff7ffffffbffffff9ffffffcfffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped763 : pool763 = values yy763 := by decide +kernel
theorem total763 : bias763 = high yy763 := by decide +kernel
theorem count763 : 469=yy763.length := by decide +kernel
def chartx763w13 : Bins := [labels 19 0x1280109010000fb00fa00f800f100d300c5008c008b00600058002f00290026002100170013,labels 22 0x10800e700cf00a1008d007700680067005d005c005b00570051002e002d002c002800190018000900070003,labels 20 0x10300f900d4009e006c006b006a00690063005f00590033002a0025001c001b001a00140012000a,labels 4 0xf200e50030001e]
theorem inspectx763w13 : compactInspect dd763 pool763 bias763 469 35160418 309 1 297 5 chartx763w13 := by decide +kernel
theorem blockx763w13 : Blocked dd763 yy763 5 309 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w13 blockx763w14
def chartx763w12 : Bins := [labels 6 0x28001c000a000900080003,labels 5 0x128010900fb00d30030,labels 2 0xe700a1]
theorem inspectx763w12 : compactInspect dd763 pool763 bias763 469 50906726 313 2 309 5 chartx763w12 := by decide +kernel
theorem blockx763w12 : Blocked dd763 yy763 5 313 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w12 blockx763w13
def chartx763w11 : Bins := [labels 12 0xe700e500a1006800670060005d00570028001e00190003,labels 16 0x109010000fb00fa00f900f800d300c5002a002600250021001c0013000a0009,labels 2 0x1280030]
theorem inspectx763w11 : compactInspect dd763 pool763 bias763 469 51414374 320 2 313 5 chartx763w11 := by decide +kernel
theorem blockx763w11 : Blocked dd763 yy763 5 320 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w11 blockx763w12
def chartx763w10 : Bins := [labels 9 0x10000d800260021001f001e0013000b0009,labels 25 0x126010d013400da00cd00cc00bd00bc0132013100b500b400b3013000b200b1012f00ae00ad00ab00a7006e002800060003,labels 15 0x12801160114011000fb00f800e000de00c400be00b1009f007100700030]
theorem inspectx763w10 : compactInspect dd763 pool763 bias763 469 58775072 336 2 320 5 chartx763w10 := by decide +kernel
theorem blockx763w10 : Blocked dd763 yy763 5 336 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w10 blockx763w11
def chartx763w9 : Bins := [labels 34 0x1280126011b0111013400e700e600db00d600cd00c10132013100b500b400b300b200b1012e00b000af00ae00ad00ab00aa00a900a800a700a1012c003a00300028000b,labels 29 0x120010d010c00f500f400e800de00cc00bd00bc013000b1012f00ac00a500a400a3007800700047003d003c003b013a00390011000600030002,labels 16 0x10800d300d000c500a200630059005500510033001c0017000a000900080007,labels 4 0x11400fd00fb00c4]
theorem inspectx763w9 : compactInspect dd763 pool763 bias763 469 35705380 358 1 336 5 chartx763w9 := by decide +kernel
theorem blockx763w9 : Blocked dd763 yy763 5 358 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w9 blockx763w10
def chartx763w8 : Bins := [labels 17 0xcc00bc00ad00a900a10074006800670060005d00550028001b001a001900060003,labels 14 0x10b010000fb00f000ef00ee00ed00af005e00260020001f001d0013,labels 11 0x69005f0033002a00250021001e001c000a00090008]
theorem inspectx763w8 : compactInspect dd763 pool763 bias763 469 36705954 367 2 358 5 chartx763w8 := by decide +kernel
theorem blockx763w8 : Blocked dd763 yy763 5 367 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w8 blockx763w9
def chartx763w7 : Bins := [labels 15 0xe300d800d700d600d000c500c100a900a20028001e001d001b00190003,labels 12 0x128011100e200dc00db00d500b3013000b2009f0013000b,labels 4 0xe500da0030001f]
theorem inspectx763w7 : compactInspect dd763 pool763 bias763 469 53646348 369 2 367 5 chartx763w7 := by decide +kernel
theorem blockx763w7 : Blocked dd763 yy763 5 369 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w7 blockx763w8
def chartx763w6 : Bins := [labels 7 0xd80026001b00190013000c0001,labels 34 0x126010d013400e600e400e300e200e100e000df00dd00dc00db00da00d700cd00c500c100bd0132013100b500b400b3013000b200b1012f00a900a20028001f000b0003,labels 12 0x12800ec00ea00e900de00d900d600d500d000c400b10030]
theorem inspectx763w6 : compactInspect dd763 pool763 bias763 469 20108300 376 2 369 5 chartx763w6 := by decide +kernel
theorem blockx763w6 : Blocked dd763 yy763 5 376 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w6 blockx763w7
def chartx763w5 : Bins := [labels 22 0x1650121011f0109010000fb00f8003100270153002600250021001e001d001c00130010000f000a00090008,labels 35 0x1280124016301230122011b0119011801170116011501140113011201110110010f010e010d00e700e6009a0090016b007500700030002201500020000d01670166000b0001,labels 14 0x120011e011c010c010b00de01540024002301520151001f0011000c]
theorem inspectx763w5 : compactInspect dd763 pool763 bias763 469 25183338 395 2 376 5 chartx763w5 := by decide +kernel
theorem blockx763w5 : Blocked dd763 yy763 5 395 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w5 blockx763w6
def chartx763w4 : Bins := [labels 20 0x108016100f700ba00550046002a0026001a0019001300110010000f000a00090008000700050004,labels 5 0x10000fb00f8001b0017]
theorem inspectx763w4 : compactInspect dd763 pool763 bias763 469 169362870 397 2 395 5 chartx763w4 := by decide +kernel
theorem blockx763w4 : Blocked dd763 yy763 5 397 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w4 blockx763w5
def chartx763w3 : Bins := [labels 30 0x10800f700d300c700bb00ba01850182007e017200690068005900550051004600450043004200410040017b0034002a001900170014000800070004,labels 9 0x8600830044001b001a000a000900050003]
theorem inspectx763w3 : compactInspect dd763 pool763 bias763 469 171462064 400 2 397 5 chartx763w3 := by decide +kernel
theorem blockx763w3 : Blocked dd763 yy763 5 400 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w3 blockx763w4
def chartx763w2 : Bins := [labels 7 0x12800b300b200a7003000280006,labels 12 0x10b00a500a400a30055002a001f001e001c000b00090003,labels 7 0x10000fb00f80130002600210013]
theorem inspectx763w2 : compactInspect dd763 pool763 bias763 469 36754438 416 2 400 5 chartx763w2 := by decide +kernel
theorem blockx763w2 : Blocked dd763 yy763 5 416 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w2 blockx763w3
def chartx763w1 : Bins := [labels 39 0x128018f01160111010d00ec00ea00e9013400e700e600e500e400e300e200e100e000df00de00dd00dc00db00da018d00d900d700d600d500d000cc00c100bc00ad00aa00a900a8007100300001,labels 15 0x18d00d8015b015a01590154002600250021001f001e001d0013000c000b,labels 7 0x12600c5013000a2002a00280008]
theorem inspectx763w1 : compactInspect dd763 pool763 bias763 469 60822542 439 2 416 5 chartx763w1 := by decide +kernel
theorem blockx763w1 : Blocked dd763 yy763 5 439 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w1 blockx763w2
def chartx763w0 : Bins := [labels 5 0x128002800210017000b,labels 22 0xc700bb00ba00b900b80185018200b300b200b000af00ae00a7005500460038002a00070006000500040003,labels 16 0x1090161010000fb00fa00f900f800260025001c001b001a00190013000a0009,labels 4 0x10b001f000d0008]
theorem inspectx763w0 : compactInspect dd763 pool763 bias763 469 36717830 469 1 439 5 chartx763w0 := by decide +kernel
theorem blockx763w0 : Blocked dd763 yy763 5 469 := singleStep smallD763 smallY763 shaped763 total763 count763 inspectx763w0 blockx763w1
theorem thin763 : Thin dd763 yy763 5 := finalRows smallY763 blockx763w0
def omit763 : Bucket := []
def perm763 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,358,359,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,336,33,34,337,338,35,36,37,38,339,340,39,40,320,41,42,43,44,45,46,47,48,321,49,50,416,51,52,53,376,54,55,56,57,313,377,378,58,314,59,60,61,379,380,62,63,381,64,417,65,66,67,418,382,68,69,70,383,419,384,71,72,73,74,439,440,75,420,341,342,322,421,422,76,343,77,423,400,401,78,424,425,426,79,80,81,82,83,84,427,85,86,428,87,88,89,90,429,91,92,93,94,95,96,369,402,441,97,98,442,99,430,443,444,100,431,445,367,432,446,447,101,102,433,103,104,105,370,434,403,404,106,435,436,437,438,107,108,109,448,395,110,396,111,449,112,113,114,115,450,116,451,117,118,119,452,453,454,120,121,315,297,309,316,122,123,124,298,317,318,125,299,319,300,126,323,127,310,324,128,129,130,131,311,312,132,133,134,135,455,136,456,457,137,405,138,344,406,360,139,140,361,362,141,363,142,345,346,347,407,458,143,459,460,461,144,408,145,348,325,146,409,410,411,326,349,147,148,149,350,412,150,151,152,153,462,154,463,413,464,155,465,466,156,157,467,468,414,158,415,159,160,161,162,163,164,165,166,385,167,168,169,170,171,172,173,174,175,176,301,302,303,177,178,304,179,180,181,305,306,386,387,182,183,388,389,390,391,184,185,186,392,393,187,394,188,189,190,191,192,193,194,195,196,197,198,199,327,200,328,329,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,397,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,307,308,330,233,234,364,235,365,366,236,331,237,238,239,240,241,242,243,244,245,332,246,247,248,249,250,251,252,253,254,255,351,352,333,256,353,371,372,257,373,258,259,260,261,368,262,263,264,265,374,266,375,267,268,269,270,271,398,272,273,274,275,276,277,278,279,280,281,282,354,283,284,285,286,287,288,334,289,290,291,355,292,356,357,293,294,335,295,399,296]
theorem choice763 : Span.exactList Quick.yy763 omit763 yy763 perm763 := by decide +kernel
theorem limit763 : Span.Limit 12 5 Fast.src763 := by
  apply Span.submit iso763 Quick.cover763 smallY763 choice763 thin763
  simp [omit763]
#print axioms limit763
end Ribbon
