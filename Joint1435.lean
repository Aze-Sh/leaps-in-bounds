import Simples
import FamilyLists
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1435 : Bucket := [69346860,71572050,19960971,21700771,36507973,38840597,76071038,9915910,135820184,148997088,251788288,268304384]
def yy1435 : Bucket := [142744891,142939451,176299067,176497723,138550635,138823019,139610475,172104811,172377195,171067499,143273291,176823371,136758579,172409907,142879965,142813405,136718557,159657053,159586397,153495645,138856653,153536589,137643253,136726773,156517493,153503861,143400117,160181301,168168697,151391609,51709561,152372857,169150073,51579513,152242809,169020025,151460153,159586617,159717689,153520441,168240345,176366809,176497881,172393689,151793001,156503401,156517737,156518761,160181545,153536809,68062665,202280137,172410057,160181577,202280265,168434929,171052273,171066609,171067633,68062641,176823473,202280113,202280241,153536817,176823505,172410065,75084294,176299322,172365114,60954938,172105066,54814058,172377450,38168010,44178866,159657180,63186140,153495772,29633996,52582644,153503988,19290548,50728440,63202760,60971440,153365748,138810683,172364859,136588533,153365621]
theorem iso1435 : Span.HOK 12 F5.h1 dd1435 [] := by decide +kernel
theorem smallD1435 : Tall.Small dd1435 := by
  have a : dd1435.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1435 : Tall.Small yy1435 := by
  have a : yy1435.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem gate1435x0k8 : Quick.rowSet dd1435 yy1435 0 8 := by decide +kernel
theorem gate1435x8k8 : Quick.rowSet dd1435 yy1435 8 8 := by decide +kernel
theorem gate1435x0k16 : Quick.rowSet dd1435 yy1435 0 16 := Quick.splitTest (a:=8) (b:=8) gate1435x0k8 gate1435x8k8
theorem gate1435x16k8 : Quick.rowSet dd1435 yy1435 16 8 := by decide +kernel
theorem gate1435x24k8 : Quick.rowSet dd1435 yy1435 24 8 := by decide +kernel
theorem gate1435x16k16 : Quick.rowSet dd1435 yy1435 16 16 := Quick.splitTest (a:=8) (b:=8) gate1435x16k8 gate1435x24k8
theorem gate1435x0k32 : Quick.rowSet dd1435 yy1435 0 32 := Quick.splitTest (a:=16) (b:=16) gate1435x0k16 gate1435x16k16
theorem gate1435x32k8 : Quick.rowSet dd1435 yy1435 32 8 := by decide +kernel
theorem gate1435x40k8 : Quick.rowSet dd1435 yy1435 40 8 := by decide +kernel
theorem gate1435x32k16 : Quick.rowSet dd1435 yy1435 32 16 := Quick.splitTest (a:=8) (b:=8) gate1435x32k8 gate1435x40k8
theorem gate1435x48k8 : Quick.rowSet dd1435 yy1435 48 8 := by decide +kernel
theorem gate1435x56k8 : Quick.rowSet dd1435 yy1435 56 8 := by decide +kernel
theorem gate1435x48k16 : Quick.rowSet dd1435 yy1435 48 16 := Quick.splitTest (a:=8) (b:=8) gate1435x48k8 gate1435x56k8
theorem gate1435x32k32 : Quick.rowSet dd1435 yy1435 32 32 := Quick.splitTest (a:=16) (b:=16) gate1435x32k16 gate1435x48k16
theorem gate1435x0k64 : Quick.rowSet dd1435 yy1435 0 64 := Quick.splitTest (a:=32) (b:=32) gate1435x0k32 gate1435x32k32
theorem cover1435 : Quick.Exhausts dd1435 yy1435 := Quick.rowSound gate1435x0k64
def plan1435 : Tall.Proof := (.done [4,4,4,4,8,8,8,8,8,8,4,4,8,8,2,4,1,2,4,1,1,2,8,8,2,8,4,4,2,4,2,2,2,8,8,8,4,4,4,8,2,4,2,2,2,2,2,2,4,8,1,1,2,2,1,4,8,8,8,1,4,1,1,8,4,2,1,4,2,4,8,2,8,1,4,2,2,1,1,8,8,1,2,2,4])
theorem col1435 : Tall.check dd1435 (yy1435.take 85) 4 plan1435 := by decide +kernel
theorem blockx1435w3 : Blocked dd1435 yy1435 4 85 := terminal smallY1435 (by decide +kernel) (Tall.checkSound smallD1435 _ col1435)
def pool1435 : ℕ := 0x124858ea8242cf55230a1da11854ed24859e83a259b01e232e40c1837e024cb36892648f41912c7a0710b73124c51b83c424dc4c2166e0a8876c848ccb94a46456a1a232b5290875a87443274a46153a5410e9d11e6c81948d89a2a8a1cd14936498b03a34c581d1962a8a1cb120746d8a8c923c546489e2a320cf15050e78b03a35253185a92a46c4c96074664903a372524d925298c2d294aa24b4a55115a52a81ad290c2d69523426caa14936550649b2a0724d9493449ca61464e530632729071939509853ca44c29e462614f2a15067948a833c8c5419e520c1af2a060cf94c6161aa23072d524c90ea9544475413247aa0d113d524d909a846c8cd493142ea60c617530858ba82628dd441946ea210b37548d8866826c5335450e25a228b52d46490d6a46446b5210e35a14925ad08c8ad68421d6b542921daa0870ed10a2a768821d3b
def bias1435 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1435 : pool1435 = values yy1435 := by decide +kernel
theorem total1435 : bias1435 = high yy1435 := by decide +kernel
theorem count1435 : 90=yy1435.length := by decide +kernel
def chartx1435w2 : Bins := [labels 4 0x450044000d0001,labels 1 0x49]
theorem inspectx1435w2 : compactInspect dd1435 pool1435 bias1435 90 153365748 86 1 85 4 chartx1435w2 := by decide +kernel
theorem blockx1435w2 : Blocked dd1435 yy1435 4 86 := singleStep smallD1435 smallY1435 shaped1435 total1435 count1435 inspectx1435w2 blockx1435w3
def chartx1435w1 : Bins := [labels 6 0x5400530055004e001b0016,labels 1 0x4f]
theorem inspectx1435w1 : compactInspect dd1435 pool1435 bias1435 90 138810427 88 2 86 4 chartx1435w1 := by decide +kernel
theorem blockx1435w1 : Blocked dd1435 yy1435 4 88 := singleStep smallD1435 smallY1435 shaped1435 total1435 count1435 inspectx1435w1 blockx1435w2
def chartx1435w0 : Bins := [labels 6 0x450044000d005700560001,labels 3 0x5400530049]
theorem inspectx1435w0 : compactInspect dd1435 pool1435 bias1435 90 136588405 90 2 88 4 chartx1435w0 := by decide +kernel
theorem blockx1435w0 : Blocked dd1435 yy1435 4 90 := singleStep smallD1435 smallY1435 shaped1435 total1435 count1435 inspectx1435w0 blockx1435w1
theorem thin1435 : Thin dd1435 yy1435 4 := finalRows smallY1435 blockx1435w0
theorem limit1435 : Span.Limit 12 4 F5.h1 := Span.submitDirect iso1435 cover1435 thin1435
#print axioms limit1435
end Ribbon
