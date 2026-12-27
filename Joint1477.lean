import Simples
import FamilyLists
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1477 : Bucket := [135009634,135408274,69485973,25450585,71469669,42116265,19596382,39127214,77148976,149013440,251788288,268304384]
def yy1477 : Bucket := [155234711,155754903,63447447,155758743,169898599,170938983,61870695,170946663,62927303,60830407,28356935,61878599,61903175,46690951,63451783,63464071,155346695,170171143,172126983,153400071,170275591,155595527,154440455,172647175,13792519,30553351,30565639,154448135,11319815,44841479,44866055,172651015,169909019,170429211,170433051,107485723,155215659,156256043,156263723,91235627,101864267,103945035,170029643,103961163,84714379,88875915,155496843,88908171,106962699,90189579,87070475,91232011,105409291,107490059,172126987,153400075,170275595,155595531,154440459,172647179,91264267,154448139,107506187,172651019,140013773,137933005,170422861,171463245,171470925,156283277,156803469,156807309,169365261,152604429,155739917,156780301,170957581,171477773,172126989,153400077,170275597,155595533,154440461,172647181,156787981,154448141,171481613,172651021,210177264]
theorem iso1477 : Span.HOK 12 F5.h3 dd1477 [] := by decide +kernel
theorem smallD1477 : Tall.Small dd1477 := by
  have a : dd1477.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1477 : Tall.Small yy1477 := by
  have a : yy1477.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem gate1477x0k8 : Quick.rowSet dd1477 yy1477 0 8 := by decide +kernel
theorem gate1477x8k8 : Quick.rowSet dd1477 yy1477 8 8 := by decide +kernel
theorem gate1477x0k16 : Quick.rowSet dd1477 yy1477 0 16 := Quick.splitTest (a:=8) (b:=8) gate1477x0k8 gate1477x8k8
theorem gate1477x16k8 : Quick.rowSet dd1477 yy1477 16 8 := by decide +kernel
theorem gate1477x24k8 : Quick.rowSet dd1477 yy1477 24 8 := by decide +kernel
theorem gate1477x16k16 : Quick.rowSet dd1477 yy1477 16 16 := Quick.splitTest (a:=8) (b:=8) gate1477x16k8 gate1477x24k8
theorem gate1477x0k32 : Quick.rowSet dd1477 yy1477 0 32 := Quick.splitTest (a:=16) (b:=16) gate1477x0k16 gate1477x16k16
theorem gate1477x32k8 : Quick.rowSet dd1477 yy1477 32 8 := by decide +kernel
theorem gate1477x40k8 : Quick.rowSet dd1477 yy1477 40 8 := by decide +kernel
theorem gate1477x32k16 : Quick.rowSet dd1477 yy1477 32 16 := Quick.splitTest (a:=8) (b:=8) gate1477x32k8 gate1477x40k8
theorem gate1477x48k8 : Quick.rowSet dd1477 yy1477 48 8 := by decide +kernel
theorem gate1477x56k8 : Quick.rowSet dd1477 yy1477 56 8 := by decide +kernel
theorem gate1477x48k16 : Quick.rowSet dd1477 yy1477 48 16 := Quick.splitTest (a:=8) (b:=8) gate1477x48k8 gate1477x56k8
theorem gate1477x32k32 : Quick.rowSet dd1477 yy1477 32 32 := Quick.splitTest (a:=16) (b:=16) gate1477x32k16 gate1477x48k16
theorem gate1477x0k64 : Quick.rowSet dd1477 yy1477 0 64 := Quick.splitTest (a:=32) (b:=32) gate1477x0k32 gate1477x32k32
theorem cover1477 : Quick.Exhausts dd1477 yy1477 := Quick.rowSound gate1477x0k64
def plan1477 : Tall.Proof := (.done [1,1,2,1,8,8,8,2,2,8,8,2,8,2,2,2,2,8,2,2,1,1,8,2,2,2,2,8,8,8,8,2,4,1,4,4,1,1,1,4,4,4,2,4,1,1,4,1,4,4,4,4,4,4,2,4,1,1,8,2,4,4,4,2,2,4,4,8,2,2,2,2,2,1,2,2,2,2,2,2,1,1,2,2,2,4,8,2,1])
theorem col1477 : Tall.check dd1477 (yy1477.take 89) 4 plan1477 := by decide +kernel
theorem blockx1477w0 : Blocked dd1477 yy1477 4 89 := terminal smallY1477 (by decide +kernel) (Tall.checkSound smallD1477 _ col1477)
theorem thin1477 : Thin dd1477 yy1477 4 := finalRows smallY1477 blockx1477w0
theorem limit1477 : Span.Limit 12 4 F5.h3 := Span.submitDirect iso1477 cover1477 thin1477
#print axioms limit1477
end Ribbon
