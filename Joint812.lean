import Simples
import FamilyLists
import ScreenGroup101
import ScreenGroup102
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd812 : Bucket := Quick.dd812
def yy812 : Bucket := Quick.yy812
theorem iso812 : Span.HOK 12 Fast.src812 dd812 [] := by decide +kernel
theorem smallD812 : Tall.Small dd812 := by
  have a : dd812.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY812 : Tall.Small yy812 := by
  have a : yy812.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan812 : Tall.Proof := (.done [8,4,1,4,4,4,2,1,4,8,8,8,2,2,2,4,4,1,1,1,1,1,1,1,2,4,1,1,1,1,1,1,1,2,2,1,1,3,1,1,8,1,1,1,1,1,1,1,2,1,2,2,1,1,2,1,8,1,8,8,2,4,2,2,2,1,8,8,2,2,2,2,1,1,4,2,2,2,2,4,4,8,4,4,4,1,1,4,2,4,4,4,4,4,4,4,16,8,4,4,4,4,4,2,2,2,4,4,4,4,4,4,4,4,1,1,1,4,1,1,8,1,1,2,1,1,2,4,4,4,2,2,1,4,2,4,2,2,4,4,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])
theorem col812 : Tall.check dd812 (yy812.take 179) 5 plan812 := by decide +kernel
theorem blockx812w0 : Blocked dd812 yy812 5 179 := terminal smallY812 (by decide +kernel) (Tall.checkSound smallD812 _ col812)
theorem thin812 : Thin dd812 yy812 5 := finalRows smallY812 blockx812w0
theorem limit812 : Span.Limit 12 5 Fast.src812 := Span.submitDirect iso812 Quick.cover812 thin812
#print axioms limit812
def dd813 : Bucket := Quick.dd813
def yy813 : Bucket := Quick.yy813
theorem iso813 : Span.HOK 12 Fast.src813 dd813 [] := by decide +kernel
theorem smallD813 : Tall.Small dd813 := by
  have a : dd813.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY813 : Tall.Small yy813 := by
  have a : yy813.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan813 : Tall.Proof := (.done [4,2,4,1,4,4,4,4,4,4,16,4,1,4,4,1,1,1,1,1,4,4,4,4,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,16,1,1,1,4,1,1,1,1,16,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,4,1,2,16,4,1,4,1,1,2,8,1,1,1,1,8,16,16,1,1,1,2,4,2,1,16,2,1,1,2,2,2,2,2,1,1,8,1,2,2,2,2,16,16,16,8,1,3,2,16,1,1,8,2,2,8,16,16,16,16,8,1,1,1,1,1,2,2,4,4,4,4,2,2,2,2,2,2,2,4,2,4,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,4,2,1,16,1,1,16,4,16,2,4,4,16,4,16,8,4,2,1,1,2,1,1,16,1,1,1,1,2,8,1,1,8,1,1,1,4,1,4,1,1,1,1,1,2,8,1,1,8,1])
theorem col813 : Tall.check dd813 (yy813.take 223) 5 plan813 := by decide +kernel
theorem blockx813w0 : Blocked dd813 yy813 5 223 := terminal smallY813 (by decide +kernel) (Tall.checkSound smallD813 _ col813)
theorem thin813 : Thin dd813 yy813 5 := finalRows smallY813 blockx813w0
theorem limit813 : Span.Limit 12 5 Fast.src813 := Span.submitDirect iso813 Quick.cover813 thin813
#print axioms limit813
def dd814 : Bucket := Quick.dd814
def yy814 : Bucket := Quick.yy814
theorem iso814 : Span.HOK 12 Fast.src814 dd814 [] := by decide +kernel
theorem smallD814 : Tall.Small dd814 := by
  have a : dd814.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY814 : Tall.Small yy814 := by
  have a : yy814.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan814 : Tall.Proof := (.done [4,2,4,4,1,2,2,2,2,2,8,2,2,2,2,2,2,2,2,4,2,4,8,8,2,16,1,16,1,16,1,1,2,2,8,2,2,2,2,1,1,2,3,1,1,2,1,2,1,1,2,1,2,2,1,1,1,8,2,1,2,1,4,4,1,1,1,1,1,1,4,1,1,1,1,1,2,8,2,2,2,2,2,1,1,1,4,2,16,16,16,2,16,4,16,1,1,1,1,1,1,1,16,16,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,16,16,2,16,1,1,1,1,1,4,1,1,1,2])
theorem col814 : Tall.check dd814 (yy814.take 140) 5 plan814 := by decide +kernel
theorem blockx814w0 : Blocked dd814 yy814 5 140 := terminal smallY814 (by decide +kernel) (Tall.checkSound smallD814 _ col814)
theorem thin814 : Thin dd814 yy814 5 := finalRows smallY814 blockx814w0
theorem limit814 : Span.Limit 12 5 Fast.src814 := Span.submitDirect iso814 Quick.cover814 thin814
#print axioms limit814
def dd815 : Bucket := Quick.dd815
def yy815 : Bucket := Quick.yy815
theorem iso815 : Span.HOK 12 Fast.src815 dd815 [] := by decide +kernel
theorem smallD815 : Tall.Small dd815 := by
  have a : dd815.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY815 : Tall.Small yy815 := by
  have a : yy815.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan815 : Tall.Proof := (.done [8,2,4,4,4,2,2,2,2,2,8,8,2,8,4,16,16,16,1,8,8,1,4,8,4,1,8,8,4,8,1,4,8,1,1,4,4,4,4,4,4,4,4,4,4,1,1,4,1,4,4,4,2,1,8,8,1,8,4,8,1,8,1,8,8,8,8,8,1,4,2,2,2,4,4,2,4,4,1,3,1,1,1,1,1,1,1,1,2,8,1,1,1,1,1,2,16,1,1,1,1,1,2,8,1,1,8,8,8,8,8,1,8,1,1,8,4,1,8,1,1,1,1,1,1,1,4,4,4,4,16,2,2,2,4,1,1,1,1,16,1,1,1,8,1,8,8,1,16,2,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,4,1,4,1,1,3,1,1,2,1,1,1,1,1,2,1,1,1,1,9,1,1,8,1,1,1,1,1,1,1,8,1,1,4,1,1,4,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,4,2,1,2,1,1,1,2,1,2,1,1,1,1,2,1,2,2,2,1,1,1,8,4,1,2,4,2,1,1,1,1,2,2,2,8,2,16,2,1,2,1,1,2,1,2,2,2,1,2,2,1,2,2,2,2,2,1,1,1,1,4,1,1,1,1,1,1,1,16,16,1,1,1])
theorem col815 : Tall.check dd815 (yy815.take 311) 5 plan815 := by decide +kernel
theorem blockx815w0 : Blocked dd815 yy815 5 311 := terminal smallY815 (by decide +kernel) (Tall.checkSound smallD815 _ col815)
theorem thin815 : Thin dd815 yy815 5 := finalRows smallY815 blockx815w0
theorem limit815 : Span.Limit 12 5 Fast.src815 := Span.submitDirect iso815 Quick.cover815 thin815
#print axioms limit815
def dd816 : Bucket := Quick.dd816
def yy816 : Bucket := Quick.yy816
theorem iso816 : Span.HOK 12 Fast.src816 dd816 [] := by decide +kernel
theorem smallD816 : Tall.Small dd816 := by
  have a : dd816.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY816 : Tall.Small yy816 := by
  have a : yy816.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan816 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,4,1,1,4,1,1,8,1,1,4,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,1,4,4,8,8,8,4,4,4,1,16,4,16,16,16,1,1,1,1,1,9,1,1,1,1,1,1,1,1,1,1,4,16,16,4,1,16,1,1,4,4,1,1,1,4,4,4,1,4,4,1,4,1,1,4,1,4,4,1,1,2,2,1,3,1,1,2,1,2,1,1,1,1,2,1,3,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1,1,1,2,3,1,2,2,1,2,1,1,2,1,1,1,1,2,1,1,1,2,1,1,1,1,2,1,8,8,1,1,1,1,16,4,1,1,1,3,1,1,1,2,1,3,1,1,1,2,1,1,1,2,2,1,2,1,2,2,1,2,2,1,1,2,2,1,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,2,1,1,2,1,1,1,1,1,1,1,2,2,2,2,2,1,2,16,4,8,16,16,2,16,4,16,2,16,2,16,10,2,2,2,2,2,2,2,2,1,1,2,2,2,16,2,2,16,2,2,8,8,4,1,1,2,2,1,2,2,2,2,2,2,16,1,2,1,3,1,1,1,1,1,1,1,1,1,1,2,1,2,2,2,1,1,1,2,2,1,2,2,2,1])
theorem col816 : Tall.check dd816 (yy816.take 332) 5 plan816 := by decide +kernel
theorem blockx816w0 : Blocked dd816 yy816 5 332 := terminal smallY816 (by decide +kernel) (Tall.checkSound smallD816 _ col816)
theorem thin816 : Thin dd816 yy816 5 := finalRows smallY816 blockx816w0
theorem limit816 : Span.Limit 12 5 Fast.src816 := Span.submitDirect iso816 Quick.cover816 thin816
#print axioms limit816
def dd817 : Bucket := Quick.dd817
def yy817 : Bucket := Quick.yy817
theorem iso817 : Span.HOK 12 Fast.src817 dd817 [] := by decide +kernel
theorem smallD817 : Tall.Small dd817 := by
  have a : dd817.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY817 : Tall.Small yy817 := by
  have a : yy817.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan817 : Tall.Proof := (.done [4,1,1,1,4,4,4,4,4,4,4,2,4,8,8,2,4,8,2,8,1,1,8,4,4,4,4,4,4,4,8,8,2,8,2,1,2,16,16,1,1,1,1,1,1,2,1,4,8,16,4,1,1,4,2,2,2,8,2,2,8,4,4,8,2,2,2,2,2,2,1,2,1,2,16,2,16,1,16,4,16,2,2,2,2,2,4,2,2,2,4,2,16,1,16,2,2,4,1,4,2,4,4,4,2,4,4,4,1,8,4,4,1,1,1,8,8,1,1,8,1,1,1,4,4,1,1,8,8,1,4,1,1,8,1,1,1,1,1,4,1,1,1,2,8,2,1,1,1,4,4,2,2,2,4,2,4,4,4,4,1,4,2,4,4,4,4,4,4,4,4,4,4,2,4,2,4,4,2,2])
theorem col817 : Tall.check dd817 (yy817.take 180) 5 plan817 := by decide +kernel
theorem blockx817w0 : Blocked dd817 yy817 5 180 := terminal smallY817 (by decide +kernel) (Tall.checkSound smallD817 _ col817)
theorem thin817 : Thin dd817 yy817 5 := finalRows smallY817 blockx817w0
theorem limit817 : Span.Limit 12 5 Fast.src817 := Span.submitDirect iso817 Quick.cover817 thin817
#print axioms limit817
def dd818 : Bucket := Quick.dd818
def yy818 : Bucket := Quick.yy818
theorem iso818 : Span.HOK 12 Fast.src818 dd818 [] := by decide +kernel
theorem smallD818 : Tall.Small dd818 := by
  have a : dd818.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY818 : Tall.Small yy818 := by
  have a : yy818.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan818 : Tall.Proof := (.done [4,4,2,4,2,4,2,2,2,8,2,2,2,2,2,2,4,2,2,2,2,4,2,2,2,2,2,2,4,2,4,4,4,4,4,4,4,4,4,1,1,1,2,1,1,4,2,2,4,2,8,4,16,2,2,4,8,2,2,4,2,2,4,4,4,2,2,2,8,16,2,4,2,2,2,2,2,2,16,2,2,8,2,10,8,2,16,2,2,2,8,8,2,2,2,2,2,16,16,8,2,2,2,2,1,1,1,1,1,1,1,1,1,16,1,3,1,1,1,1,2,1,1,1,2,2,2,2,2,1,1,3,1,3,1,1,3,2,1,1,1,2,1,1,1,1,1,1,1,9,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,2,1,3,1,1,1,2,1,1,1,1,1,1,1,2,1,1,16,1,1,16,1,1,16,1,1,2,1,1,1,16,1,1,2,2,2,2,2,1,1,1,1,1,16,2,1,1,1,1,1,1,2,2,1,1,1,1,1,4,1,1,16,1,1,8,1,1,1,2,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,1,2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,16,2,2,1,16,1,1,1,8,8,8,2,2,8,2,2,8,1,4,2,4,4,4,2,1,8,1,8,1,16,8,2,4,1])
theorem col818 : Tall.check dd818 (yy818.take 302) 5 plan818 := by decide +kernel
theorem blockx818w0 : Blocked dd818 yy818 5 302 := terminal smallY818 (by decide +kernel) (Tall.checkSound smallD818 _ col818)
theorem thin818 : Thin dd818 yy818 5 := finalRows smallY818 blockx818w0
theorem limit818 : Span.Limit 12 5 Fast.src818 := Span.submitDirect iso818 Quick.cover818 thin818
#print axioms limit818
def dd819 : Bucket := Quick.dd819
def yy819 : Bucket := Quick.yy819
theorem iso819 : Span.HOK 12 Fast.src819 dd819 [] := by decide +kernel
theorem smallD819 : Tall.Small dd819 := by
  have a : dd819.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY819 : Tall.Small yy819 := by
  have a : yy819.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan819 : Tall.Proof := (.done [1,1,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,1,1,4,1,4,1,1,4,4,1,4,8,1,1,4,1,1,1,1,1,1,2,2,4,8,4,2,4,4,4,16,1,2,2,4,4,4,1,2,1,2,2,2,2,2,8,2,2,2,1,2,2,2,8,8,2,2,3,1,2,2,2,8,1,1,2,1,2,16,1,8,8,1,2,2,8,2,16,2,1,1,1,1,1,8,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2,8,2,16,1,2,2,2,2,2,4,4,4,4,4,1,1,1,4,1,2,1,1,1,1,2,16,1,1,1,4,8,8,8,8,1,1,1,16,4,8,1,1,1,1,1])
theorem col819 : Tall.check dd819 (yy819.take 196) 5 plan819 := by decide +kernel
theorem blockx819w0 : Blocked dd819 yy819 5 196 := terminal smallY819 (by decide +kernel) (Tall.checkSound smallD819 _ col819)
theorem thin819 : Thin dd819 yy819 5 := finalRows smallY819 blockx819w0
theorem limit819 : Span.Limit 12 5 Fast.src819 := Span.submitDirect iso819 Quick.cover819 thin819
#print axioms limit819
def dd820 : Bucket := Quick.dd820
def yy820 : Bucket := Quick.yy820
theorem iso820 : Span.HOK 12 Fast.src820 dd820 [] := by decide +kernel
theorem smallD820 : Tall.Small dd820 := by
  have a : dd820.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY820 : Tall.Small yy820 := by
  have a : yy820.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan820 : Tall.Proof := (.done [4,16,2,4,4,16,1,4,1,1,2,2,2,16,1,2,8,1,2,8,1,2,2,4,2,1,1,1,2,16,8,1,1,2,1,8,2,1,2,16,8,16,16,1,8,8,8,8,1,1,8,16,1,1,16,1,8,2,16,16,16,1,1,16,16,4,4,2,16,1,8,4,2,2,2,2,8,8,8,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,8,2,2,4,2,4,2,2,2,1,2,1,3,1,1,2,1,1,1,1,1,2,1,4,1,4,2,2,2,2,2,1,4,8,4,1,1,1,8,8,4,8,4,4,4,4,4,1,1,1,16,4,8,4,2,4,4,1,1,1,1,1,1,1,1,1,1,4,4,1,8,8,1,8,8,8,8,16,8,1,2,8,8,2,1,8,1,1])
theorem col820 : Tall.check dd820 (yy820.take 183) 5 plan820 := by decide +kernel
theorem blockx820w0 : Blocked dd820 yy820 5 183 := terminal smallY820 (by decide +kernel) (Tall.checkSound smallD820 _ col820)
theorem thin820 : Thin dd820 yy820 5 := finalRows smallY820 blockx820w0
theorem limit820 : Span.Limit 12 5 Fast.src820 := Span.submitDirect iso820 Quick.cover820 thin820
#print axioms limit820
def dd821 : Bucket := Quick.dd821
def yy821 : Bucket := [168437823,172623935,172632095,134753903,168438831,152571471,144182887,176688743,177213031,699515,172069435,34253883,136981563,168438843,170011707,168463419,168526907,34515003,172656699,54962203,34516011,34253939,34325683,172657715,65015443,27552403,145493667,145509027,145509539,145501731,145501827,172624189,160514845,143142701,176688941,143206189,168439085,176303405,176696621,168502573,67871865,168463673,168527161,172656953,101426233,93636697,51627289,34516265,101426289,38901553,173115185,173118257,172657969,145501985,50531134,151194430,167971646,50561854,151225150,168002366,134973758,50563390,151226686,168003902,21596478,155814206,139036990,151619902,54626622,155289918,172067134,38439230,172656958,139102526,168462654,54692158,155355454,172132670,55085374,155748670,172525886,168495422,55118142,155781438,172558654,172624190,168526142,55148862,155812158,172589374,172654910,19032638,153233982,151210558,153176638,153242174,50577982,155813950,172656702,151210782,50578206,168528158,55150878,155814174,172591390,172656926,151620718,134885166,34279214,168496942,134942510,50532142,151195438,167972654,50925358,151588654,168365870,168431406,34309934,168527662,134973230,50562862,151226158,168003374,50956078,151619374,168396590,168462126,168494894,168495918,168526638,34254126,168439086,34311470,168529198,134974766,50564398,151227694,168004910,50957614,151620910,168398126,168463662,168496430,168527150,34515246,50768174,51161390,168528174,151882030,155552046,55150894,155814190,172591406,54954286,172656942,136982062,168496686,153685550,168527406,168528942,152602446,151620942,152667470,152669262,168496910,168527630,51611406,152667918,51626766,168529166,51627278,54962446,168528182,55150902,155814198,172591414,172656950,161565462,144280678,152669286,210340966,160533606,211324006,136982310,144846630,145239846,168496934,145297190,153685798,161550118,178392870,168527654,51611430,152667942,162596646,145500966,153889574,161753894,153946918,178400550,168529190,55151910,155815206,172592422,172657958,162598438,28600870,153963046,162613798,14273574,162614310,114461734,153963270,86155898,67865722,84118650,84511866,69903482,86606970,16977850,50532282,33755066,50401210,50466746,50530234,50531258,34278842,50531770,50924986,50532026,52498106,52563642,50562746,52528826,52594362,50578106,52544186,52609722,17026234,18992314,19057850,67865786,50564282,84118714,100895930,19500218,86609082,69831866,84511930,52530362,86084794,102862010,69897402,101354682,52595898,86150330,102927546,86543546,101387450,86576314,50578618,52544698,52610234,101418170,86607034,17287354,84396218,67619002,84134074,19253434,86362298,69585082,84265146,86100154,19318970,86427834,69650618,84330682,86165690,86296762,84363450,86329530,86395066,84379834,19761338,86345914,86608058,52857018,86411450,103188666,84394170,86360250,52871354,86425786,103203002,50532154,151195450,167972666,50562874,151226170,168003386,134974778,50564410,151227706,168004922,151620922,168463674,168496442,168527162,151882042,155552058,155814202,54954298,172656954,202083386,86608954,153717818,204049466,204115002,155555898,52865082,84396090,86362170,86427706,153978938,50532250,101420186,86609050,52865178,84396186,86362266,86427802,168529178,67865834,84118762,84511978,86607082,202083434,34279338,50532266,151195562,167972778,50925482,168431530,168495018,168496042,168496554,151850410,168496810,153685674,168527530,153716394,17288362,19254442,19319978,153439402,84380842,101420202,168529066,202083498,19762346,153980074,137202858,151882922,86346922,153455786,203787434,86609066,153717930,204049578,52858026,86412458,103189674,204115114,153914538,153947306,52872362,153978026,84396202,86362282,86427818,153979050,168496938,168527658,34516266,168529194,151883050,153979946,87204554,168497034,153980042,101420146,50532274,52498354,52563890,52825010,52871858,19516594,101420210,86609074,84396210,19777714,86362290,86624434,86427826,168529202,153718066,55151922,155815218,172592434,172657970,157846834,155556146,153979186,101420258,19730338,153423778,52826018,153882530,153946018,153947042,153947554,153947810,153978530,153963170,162613922,19778722,153963682,153980066,145501986,153947938,153978658,153980194,153948034,153963394,153963906,50531260,50578108,168528188,55150908,155814204,172591420,172656956,51594140,9661084,18049692,11627164,28404380,20015772,26307228,27355804,11692700,20081308,28338844,28387996,28396188,28402332,51626652,28403868,51619996,51626780,28404252,162605596,162613788,14268444,34279340,168497068,134942636,50532268,151195564,167972780,50925484,151588780,168365996,168431532,168495020,168496044,168496556,168496812,145297068,153685676,161549996,178392748,168527532,161565356,161565868,168529068,134950700,142815020,143208236,168496940,168527660,34319660,168504620,168529196,145305132,18720972,134950796,168497036,168504716,145305228,28404364,162605708,162613900,51626676,28404372,168497060,153685924,153947044,153963172,162613924,145305380,153955108,19753860,153955204,153963396,50532280,101387704,101420216,86609080,84396216,86362296,86427832,101420344,168529208,202083640,28404376,18725016,17276136,84352232,84380904,168497064,153980072,1031368,153948064,34310462,168528190,55150910,38373694,172591422,50956606,168397118,168527934,55150654,172591166,34311354,101420218,50957498,101289146,101419194,34311482,168529210,50957626,168398138,168528186,55150906,172591418,101420090,168528954,168497066,134942634,151588778,168365994,168497058,153948066,137170850,151850914,153685922]
theorem iso821 : Span.HOK 12 Fast.src821 dd821 [] := by decide +kernel
theorem smallD821 : Tall.Small dd821 := by
  have a : dd821.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY821 : Tall.Small yy821 := by
  have a : yy821.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan821 : Tall.Proof := (.done [4,4,8,2,8,2,2,2,2,16,4,16,2,8,8,8,8,16,8,16,16,16,4,8,2,2,2,2,2,2,2,4,4,2,2,8,8,8,8,8,16,8,8,8,4,1,4,8,4,4,4,4,8,2,4,4,4,4,4,4,4,4,4,4,4,12,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,1,2,1,1,2,4,8,8,1,4,4,4,8,8,4,8,2,4,12,8,4,2,4,2,2,4,8,4,12,4,4,4,4,4,8,4,4,4,4,4,8,8,8,24,8,4,4,8,4,8,8,8,8,8,4,8,8,8,8,8,4,8,8,8,8,2,4,2,4,8,8,8,8,8,4,4,4,8,4,8,4,8,4,4,4,4,4,2,8,8,8,8,8,2,2,2,8,2,2,2,2,4,4,8,2,2,2,2,2,2,8,8,8,8,8,2,1,1,1,1,1,16,2,4,16,8,8,16,16,4,20,4,16,4,4,4,2,4,2,4,2,2,4,4,4,4,1,1,1,1,1,16,8,8,16,8,24,16,8,1,8,1,16,16,16,16,16,8,16,16,4,1,1,16,16,1,5,4,1,1,17,1,1,1,1,17,1,1,1,1,1,1,1,16,8,16,8,16,16,16,4,1,1,1,1,4,2,2,4,4,4,2,4,4,4,2,8,2,8,4,4,4,16,8,8,8,2,2,2,16,16,4,1,1,8,4,16,16,16,1,1,1,4,16,16,8,16,8,4,4,2,4,2,8,4,4,8,2,4,2,4,2,1,1,1,2,16,16,8,8,8,10,2,2,16,2,2,8,2,2,16,16,16,8,2,2,16,2,1,1,1,8,4,4,8,8,8,2,16,4,2,16,4,2,2,4,4,1,16,16,16,1,1,1,16,2,2,4,2,2,8,8,4,4,16,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,1,2,4,4,4,4,4,4,4,4,4,1,1,3,1,1,1,1,1,1,1,1,1,1,1,4,1,1,2,1,8,4,12,8,4,2,4,2,2,8,4,8,4,8,8,2,2,2,2,4,1,1,8,2,2,2,8,4,8,8,8,2,1,2,8,8,2,1,1,1,1,1,8,2,2,1,1,2,2,2,2,2,4,4,16,8,1,1,1,4,4,4,1,1,16,16,16,4,2,16,2])
theorem col821 : Tall.check dd821 (yy821.take 536) 5 plan821 := by decide +kernel
theorem blockx821w2 : Blocked dd821 yy821 5 536 := terminal smallY821 (by decide +kernel) (Tall.checkSound smallD821 _ col821)
def pool821 : ℕ := 0x9290fa248687d120b43e8925a1f44a0b0fa250487d524243ea90161f54a0b0faa505c61d182e30e94931274349893a505c49d282634e86131a74a0b8d3a105c69d182e22e8c1319743098cba305c65d082e32e9493107c349883e505c41f282624f8613127ca49893e124c49f0d2624f9417127c20b893e49687d0003ef32125b1950a0b0fa8283c674141c73a020f39d011db8980d8b54c302e34e14171a7060b8d38293645c149722e0a0f91705298cb8305c65c182c36e06061f7092d4b8449695c204b5ae1125a56488a92f244d8a55224b52a9125a17489290fa450587d206c5aa5062785689b14a8c4d8954606c5aa311525d18a0b2d8c50587c6202cbe3023b51988a92e2c505c696282cb4b04175a58a0b872c50587962224bcb11065e5880b2f2c505c656268532b13429558a0b86ac551075626843ab12521d588a90eac5058756282c36b14161758a0b07ac50507d628243eb12121f583090fac50187d6240c3eb06061f5880b0fac50587d6082c3eb01b370389b14a1c4d8950e06c5a8706278638313a89c0d8b44e0c4f0a70362c5381b14a9c0d8954e06c1aa70264d5380b26a9c0d0b54e0645aa70262d5381b16a9c058b54e044daa70126d538313439c525449e292624f12931278349893c505c49e0c0f0af0606177892d4d82496a5c124b43e0925b1a4492d8722496879122b0bc8925b194492d4ca2096e65126c52a8925a954492d86a2496875124b4368925a174492d07a249607d10c983e8924a1f4412d0fa2305c67124b624c928b32649688d325254699292634c92931a643498d32494c699282e34c8a4d9164529c8b2292e45904b722c8a0f91645298cb2305c65904a732c864d85643260bb219107d90c843ec86061f6460b8c72496c645282c3e28a65459492d8c2a486c695282e34a841d5a54a0b872a505879524b622a8a4d9154525c8aa283e45524b612a864d895492d0caa496465530aa32a8c4d19545268caa193465530a632a925319545298caa612c655249632a8a4b195490d8caa416c65524b632a825b1954c0b8caa505c655182e32a8a0f19549254caa0936655049732a820f995492986aa505c35524a43aa94161d5490d0daa50586d5282c2ea94160f54a0a0faa18487d5280c3ea92061f543030faa10587d5302e31a8a5309d45098cea281c675102e33a94171a34526c89a292e44d141f226864d51345298c9a305c64d0c0c3e6925b1074526c83a292e41d141f20e864d5074945983a615461d30a630e925318745298c3a605c61d292a24e868d1274949893a4a2c49d243624e94170a74a0b0d3a505469d242634e94071a749038d3a181c69d202e34e94070e74903873a181c39d280c3ce92061e743030f3a313605d149b02e864d8174525c0ba283e05d189a22e8a4d117432688ba294c45d149622e825b117450788ba293245d149522e8a0e9174524c8ba291645d141b22e884d9174526c8ba093645d148722e8a0b9174425c8ba292e45d049722e8a079174407c8ba283e45d041f22e8a53097460b84ba191625d0c8712e860789745290cba305865d14a232e8c4519745228cba191465d182a32e885519746218cba290c65d0c8632e8a1319744298cba294c65d04a632e8c0719745038cba181c65d102e32e82459974121ccba081e65d0c8b0ae86438574303c2ba191435d0c861ae86070d743220eba190875d0c0c3ae86121b743030dba10586dd0c0c2ee86060f743020fba18087dd080c3ee86061f741030fba294c23d10aa91e8a1318f45038c7a205c63d148a89e925a960c6d28c264d8a61303673099362944c92d4a260da351326c438994951a4ca498d264a4c6930d2634994171a4caa22d2649685932690ac99258564c8ac2b264d8839324661c986270e4ca0b8726551079326843c992521e4c8a90f26505879322a0bc991445e4c82a2f2664c46332646319991318cc9198c6644cc63326852c59495126ca4989364a4c49b0d2624d9417126c346a90e189e287282e3438627861c919870e189c387282e1c394161e1c9198c4e48cc2a7242635392310e9ca0b8c2e505c31724a438b94161c5c82a2e2e52544970d1a24b9493125c949892e1a4c497251624b921b125ca0b892e18654970c1aa4b841d525ca0b852e5058697282a34b94131a5c9098d2e184c697280e34b92071a5c3038d2e405c697282e34b84171a5ca0a2d2e1055697282e0cb9416165ca0b072e505439728261cb92130e5c309872e501c397240e1cb86070e5c80b872e505c397082e1cb94141e5ca090f2e48487970c243cb94061e5c9030f2e1818797202c3cb94161e5c20b0f2e4051797242631b9495123ca49891e4a4c48f0d262479417123c303c31e481a58f292a20f9293107c303c23e491251f248528f9206947c9222a3e091351f292a04f9493027c949813e1a4c09f282e04f9494127ca49093e4a4849f0d2424f9416127ca48893e4a4449f0d2224f9485127c942893e1a1449f282a24f9095127ca4a893e125449f290624f9283127c341893e484c49f212624f9293127c149893e501c49f240e24f8607127c80b893e501c19f240e0cf8607067ca030b3e481859f0c0c2cf91585e42a4a8d31528c998a9461cc44a32e6260ba47110756948c4f1464b2990b260ba439525449ca82e14e54151a7240ba4795059296aa20b4b55045a5aa0a2d2d4449396aa203cb51105e5a991431d525049ea2b0ba0d1585c468ac4ca34562551a2b03a8c348d5263e00e935254619882f12cc41558e620eac2b1a3540da92a20ec41d5076a0b843b505461da888b0ed414587682a2c3b105561da90648ec01558f6a900e675440733a260399d2301c9ea0a2c2f4041737a928a07d494107ea0a283f
def bias821 : ℕ := 0xfffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffff9ffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped821 : pool821 = values yy821 := by decide +kernel
theorem total821 : bias821 = high yy821 := by decide +kernel
theorem count821 : 569=yy821.length := by decide +kernel
def chartx821w1 : Bins := [labels 15 0x204020201ff01f801f701f601c901c601c501c400cf00c600c3002d0020,labels 7 0x20301b001a801a400c200b9001e]
theorem inspectx821w1 : compactInspect dd821 pool821 bias821 569 34179130 560 2 536 5 chartx821w1 := by decide +kernel
theorem blockx821w1 : Blocked dd821 yy821 5 560 := singleStep smallD821 smallY821 shaped821 total821 count821 inspectx821w1 blockx821w2
def chartx821w0 : Bins := [labels 36 0x216020b020a020901f901f101b601950185017d014c0149014401410127012601240123012201210120011b01180117011601150114011300db00da00d600d4002d002c00280013,labels 17 0x21001cd01cc01cb01ca01c901bc018d0125011400ee005b00310030002e00200019,labels 6 0x1d101c601c501c400cf0002]
theorem inspectx821w0 : compactInspect dd821 pool821 bias821 569 134811554 569 2 560 5 chartx821w0 := by decide +kernel
theorem blockx821w0 : Blocked dd821 yy821 5 569 := singleStep smallD821 smallY821 shaped821 total821 count821 inspectx821w0 blockx821w1
theorem thin821 : Thin dd821 yy821 5 := finalRows smallY821 blockx821w0
def omit821 : Bucket := []
def perm821 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,536,537,60,61,62,63,64,538,65,539,540,66,541,67,542,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,543,544,97,545,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,546,547,242,243,244,245,246,247,248,548,249,549,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,550,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,551,552,302,303,304,305,553,306,554,307,308,309,555,310,311,556,312,557,313,314,558,559,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,560,561,340,341,342,343,562,563,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,564,416,565,566,567,417,568,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535]
theorem choice821 : Span.exactList Quick.yy821 omit821 yy821 perm821 := by decide +kernel
theorem limit821 : Span.Limit 12 5 Fast.src821 := by
  apply Span.submit iso821 Quick.cover821 smallY821 choice821 thin821
  simp [omit821]
#print axioms limit821
def dd822 : Bucket := Quick.dd822
def yy822 : Bucket := Quick.yy822
theorem iso822 : Span.HOK 12 Fast.src822 dd822 [] := by decide +kernel
theorem smallD822 : Tall.Small dd822 := by
  have a : dd822.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY822 : Tall.Small yy822 := by
  have a : yy822.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan822 : Tall.Proof := (.done [4,1,8,8,8,2,8,8,1,4,1,1,1,2,8,4,1,8,8,8,8,4,4,4,4,1,4,4,20,4,4,4,4,4,1,4,1,1,4,4,4,4,4,4,1,1,1,1,1,4,1,4,1,1,1,2,4,1,4,1,1,1,16,4,4,2,2,8,2,8,2,4,2,2,2,2,4,1,1,2,1,1,2,8,1,1,2,1,1,1,1,1,1,1,1,16,8,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,2,2,1,1,1,1,2,2,8,2,4,2,4,2,1,1,4,1,4,4,4,4,1,4,1,4,4,4,4,4,2,1,1,2,3,1,16,1,1,1,1,1,1,2,16,2,1,1,1,1,16,1,1,1,1,1,1,1,1,2,2,1,8,8,8,8,8,8,8,4,1,8,8,4,8,2,4,2,4,4,8,8,8,8,8,2,2,4,4,2,4,1,16,1,2,2,1,2,2,4,1])
theorem col822 : Tall.check dd822 (yy822.take 216) 5 plan822 := by decide +kernel
theorem blockx822w0 : Blocked dd822 yy822 5 216 := terminal smallY822 (by decide +kernel) (Tall.checkSound smallD822 _ col822)
theorem thin822 : Thin dd822 yy822 5 := finalRows smallY822 blockx822w0
theorem limit822 : Span.Limit 12 5 Fast.src822 := Span.submitDirect iso822 Quick.cover822 thin822
#print axioms limit822
def dd823 : Bucket := Quick.dd823
def yy823 : Bucket := Quick.yy823
theorem iso823 : Span.HOK 12 Fast.src823 dd823 [] := by decide +kernel
theorem smallD823 : Tall.Small dd823 := by
  have a : dd823.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY823 : Tall.Small yy823 := by
  have a : yy823.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan823 : Tall.Proof := (.done [1,1,4,1,1,1,4,4,4,4,2,4,2,4,4,4,8,4,2,4,4,4,4,2,2,8,2,2,2,2,2,1,2,1,4,2,4,8,2,1,2,8,2,1,2,8,2,2,8,1,1,3,1,1,1,8,1,2,2,2,2,1,1,1,1,1,8,2,8,2,1,4,2,1,2,2,1,2,4,8,1,1,8,2,8,1,2,1,2,2,1,1,1,1,1,1,8,8,4,12,8,8,8,4,8,8,8,4,4,8,4,2,4,8,4,1,4,2,1,2,2,2,1,2,2,2,2,1,2,2,2,2,2,2,1,2,1,2,4,2,1,8,8,1,4,4,4,4,2,4,1,4,4,4,2,4,2,1,4,1,1,1,1,1,4,2,4,1,1,1,8,8,4,2,4,1,4,2])
theorem col823 : Tall.check dd823 (yy823.take 178) 5 plan823 := by decide +kernel
theorem blockx823w0 : Blocked dd823 yy823 5 178 := terminal smallY823 (by decide +kernel) (Tall.checkSound smallD823 _ col823)
theorem thin823 : Thin dd823 yy823 5 := finalRows smallY823 blockx823w0
theorem limit823 : Span.Limit 12 5 Fast.src823 := Span.submitDirect iso823 Quick.cover823 thin823
#print axioms limit823
end Ribbon
