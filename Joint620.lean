import Simples
import FamilyLists
import ScreenGroup77
import ScreenGroup78
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd620 : Bucket := Quick.dd620
def yy620 : Bucket := Quick.yy620
theorem iso620 : Span.HOK 12 Fast.src620 dd620 [] := by decide +kernel
theorem smallD620 : Tall.Small dd620 := by
  have a : dd620.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY620 : Tall.Small yy620 := by
  have a : yy620.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan620 : Tall.Proof := (.done [1,2,4,1,1,1,1,1,3,1,8,1,1,1,1,1,1,2,2,2,2,1,2,2,2,1,2,8,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,8,1,1,16,1,1,1,2,2,2,2,1,2,16,4,4,8,1,1,1,8,4,1,4,4,4,4,8,8,4,4,8,1,1,4,2,4,2,2,2,2,2,1,2,6,2,2,2,2,2,2,2,16,2,2,1,2,2,2,2,2,2,2,2,2,1,4,8,8,2,2,2,2,2,2,10,2,2,2,2,2,2,2,2,8,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,10,2,2,2,2,2,2,2,2,2,2,2,8,2,4,2,2,8,8,8,8,8,1,2,4,4,4,8,8,8,4,4,4,1,4,1,3,1,1,1,1,1,1,1,1,1,1,2,8,1,4,2,1,2,8,4,4,4,8])
theorem col620 : Tall.check dd620 (yy620.take 209) 5 plan620 := by decide +kernel
theorem blockx620w0 : Blocked dd620 yy620 5 209 := terminal smallY620 (by decide +kernel) (Tall.checkSound smallD620 _ col620)
theorem thin620 : Thin dd620 yy620 5 := finalRows smallY620 blockx620w0
theorem limit620 : Span.Limit 12 5 Fast.src620 := Span.submitDirect iso620 Quick.cover620 thin620
#print axioms limit620
def dd621 : Bucket := Quick.dd621
def yy621 : Bucket := Quick.yy621
theorem iso621 : Span.HOK 12 Fast.src621 dd621 [] := by decide +kernel
theorem smallD621 : Tall.Small dd621 := by
  have a : dd621.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY621 : Tall.Small yy621 := by
  have a : yy621.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan621 : Tall.Proof := (.done [2,8,4,2,8,8,8,8,8,4,8,2,2,8,4,2,8,8,4,4,4,8,8,8,8,4,4,1,16,1,4,4,12,16,16,4,16,4,4,4,2,4,4,4,1,4,4,4,4,4,1,3,2,2,1,1,2,2,2,2,2,16,1,2,2,1,1,1,2,2,2,2,2,10,2,2,2,2,2,2,2,2,2,2,10,2,2,2,2,2,2,2,2,2,8,2,2,2,2,8,2,2,2,8,4,2,8,2,4,4,2,4,8,2,4,4,4,4,4,8,4,8,8,4,4,4,1,1,1,2,2,2,2,16,4,1,1,4,2,6,2,2,2,1,1,2,2,2,2,4,4,4,6,2,2,2,2,4,2,2,8,4,4,4,2,4,4,4,2,2,8,8,8,8,8,2,8,8,4,8,8,4,4,1,2,1,4,4,4,1,1,1,8,8,8,8,8,8,8,4,8,4,2,4,1,8,8,1,8,4,12,8,8,8,4,4,8,8,4,4,4,1,1,1,1,1,4,4,1,8,2,8,2,4,4,16,2,2,2,2,16,16,4,16,2,2,2,2,8,8,16,8,16,2,8,2,2,2,8,1,1,8,4])
theorem col621 : Tall.check dd621 (yy621.take 263) 5 plan621 := by decide +kernel
theorem blockx621w0 : Blocked dd621 yy621 5 263 := terminal smallY621 (by decide +kernel) (Tall.checkSound smallD621 _ col621)
theorem thin621 : Thin dd621 yy621 5 := finalRows smallY621 blockx621w0
theorem limit621 : Span.Limit 12 5 Fast.src621 := Span.submitDirect iso621 Quick.cover621 thin621
#print axioms limit621
def dd622 : Bucket := Quick.dd622
def yy622 : Bucket := Quick.yy622
theorem iso622 : Span.HOK 12 Fast.src622 dd622 [] := by decide +kernel
theorem smallD622 : Tall.Small dd622 := by
  have a : dd622.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY622 : Tall.Small yy622 := by
  have a : yy622.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan622 : Tall.Proof := (.done [2,2,1,2,1,1,1,1,8,8,8,2,1,1,1,4,1,1,1,1,1,1,8,1,1,1,1,1,1,2,8,8,2,4,4,2,1,2,2,1,1,8,8,1,1,1,1,2,1,2,8,2,2,2,2,2,2,2,2,2,4,4,8,4,8,4,2,2,2,1,1,8,4,8,4,1,8,1,1,1,3,1,1,1,1,1,1,1,1,1,8,2,2,1,2,2,8,1,1,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,4,4,1,4,4,1,8,1,8,2,2,2,2,2,1,1,1,2,1,1,1,2,2,2,2,2,2,2,2,2,2,1,8,4,4,1,1,1,4,2,2,2,2,2,2,2,2,2,1,1,8,2,2])
theorem col622 : Tall.check dd622 (yy622.take 168) 5 plan622 := by decide +kernel
theorem blockx622w0 : Blocked dd622 yy622 5 168 := terminal smallY622 (by decide +kernel) (Tall.checkSound smallD622 _ col622)
theorem thin622 : Thin dd622 yy622 5 := finalRows smallY622 blockx622w0
theorem limit622 : Span.Limit 12 5 Fast.src622 := Span.submitDirect iso622 Quick.cover622 thin622
#print axioms limit622
def dd623 : Bucket := Quick.dd623
def yy623 : Bucket := Quick.yy623
theorem iso623 : Span.HOK 12 Fast.src623 dd623 [] := by decide +kernel
theorem smallD623 : Tall.Small dd623 := by
  have a : dd623.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY623 : Tall.Small yy623 := by
  have a : yy623.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan623 : Tall.Proof := (.done [4,4,4,1,8,8,4,4,4,4,4,4,4,4,16,16,1,1,1,1,4,2,4,2,4,2,16,1,1,16,1,1,2,4,4,1,1,16,4,1,1,1,1,1,1,1,16,1,1,1,1,1,2,1,1,2,2,2,4,4,4,2,2,4,1,8,8,1,1,1,1,8,1,1,1,4,8,4,4,4,8,1,1,1,1,8,1,1,16,1,1,1,1,8,1,1,3,1,1,1,2,1,1,1,1,1,8,1,8,1,8,1,1,1,1,1,16,1,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,1,2,2,1,2,2,16,2,2,2,2,2,16,1,16,16,16,2,16,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,8,2,2,2,2,1,2,2,1,16,1,1,1,2,2,2,2,1,1,4,2,16,2,1,2,2,2,2,2,1,1,2,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,16,1,1,1,1,2,1,1,1,2,1,2,1,1,1,2,1,1,1,3,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,4,1,1,1,3,1,1,1,1,2,8,2,1,1,1,1,1,2,1,1,1,1,1,16,1,1,1,2,1,1,1,1,3,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,16,1,1,16,16,1,1,1,1,2,1,1,1,1,1,3,1,1,8,1,2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,2,8,1,1,1,1,1])
theorem col623 : Tall.check dd623 (yy623.take 396) 5 plan623 := by decide +kernel
theorem blockx623w0 : Blocked dd623 yy623 5 396 := terminal smallY623 (by decide +kernel) (Tall.checkSound smallD623 _ col623)
theorem thin623 : Thin dd623 yy623 5 := finalRows smallY623 blockx623w0
theorem limit623 : Span.Limit 12 5 Fast.src623 := Span.submitDirect iso623 Quick.cover623 thin623
#print axioms limit623
def dd624 : Bucket := Quick.dd624
def yy624 : Bucket := Quick.yy624
theorem iso624 : Span.HOK 12 Fast.src624 dd624 [] := by decide +kernel
theorem smallD624 : Tall.Small dd624 := by
  have a : dd624.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY624 : Tall.Small yy624 := by
  have a : yy624.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan624 : Tall.Proof := (.done [1,1,1,1,4,4,4,4,4,4,4,4,4,4,1,4,2,8,2,2,8,2,1,1,2,2,2,2,1,2,2,2,2,1,1,1,2,1,2,1,2,2,2,6,2,4,4,2,2,2,2,4,2,2,2,4,4,4,1,4,8,2,4,4,4,4,4,12,8,4,4,4,4,4,8,4,4,4,4,4,1,4,4,4,4,1,1,8,8,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,4,4,8,4,1,4,2,2,4,4,2,4,4,4,4,4,4,2,1,1,4,8,4,8,4,4,4,4,2,8,2,8,8,8,2,8,2,2,2,2,2,2,2,2,1,2,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,2,2,2,1,1,1,2,2,1,1,1,2,6,2,4,4,2,2,8,4,4,8,2,4,2,2,2,4,1,2,2,2,4,1,1,1,1,1,2,4,1,2,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,4,1])
theorem col624 : Tall.check dd624 (yy624.take 243) 5 plan624 := by decide +kernel
theorem blockx624w0 : Blocked dd624 yy624 5 243 := terminal smallY624 (by decide +kernel) (Tall.checkSound smallD624 _ col624)
theorem thin624 : Thin dd624 yy624 5 := finalRows smallY624 blockx624w0
theorem limit624 : Span.Limit 12 5 Fast.src624 := Span.submitDirect iso624 Quick.cover624 thin624
#print axioms limit624
def dd625 : Bucket := Quick.dd625
def yy625 : Bucket := Quick.yy625
theorem iso625 : Span.HOK 12 Fast.src625 dd625 [] := by decide +kernel
theorem smallD625 : Tall.Small dd625 := by
  have a : dd625.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY625 : Tall.Small yy625 := by
  have a : yy625.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan625 : Tall.Proof := (.done [4,4,16,4,4,1,1,1,8,16,2,2,2,8,2,2,2,2,1,4,4,4,4,4,4,2,2,1,4,8,8,2,8,2,8,2,8,2,2,1,1,8,2,2,8,4,4,8,8,1,8,8,8,2,4,2,4,4,4,4,2,4,2,1,1,4,2,4,1,4,2,2,2,1,1,16,2,1,1,2,2,1,1,2,2,8,8,8,1,1,8,1,1,1,2,1,1,16,2,2,2,1,1,1,2,2,1,1,1,1,2,1,2,1,8,2,8,8,8,8,8,2,8,8,8,1,1,2,1,4,4,2,2,2,1,1,1,8,8,2,1,1,1,3,2,1,1,2,2,4,16,16,16,1,1,8,1,8,16,1,4,4,4,1,4,1,1,4,4,1,4,4,2,2,2,4,2,2,2,4,2,2,2,16,2,2,4,2,2,1,1,1,1,2,2,2,16,2,1,1,1,1,8,16,8,1,2,4,2,2,2,8])
theorem col625 : Tall.check dd625 (yy625.take 212) 5 plan625 := by decide +kernel
theorem blockx625w0 : Blocked dd625 yy625 5 212 := terminal smallY625 (by decide +kernel) (Tall.checkSound smallD625 _ col625)
theorem thin625 : Thin dd625 yy625 5 := finalRows smallY625 blockx625w0
theorem limit625 : Span.Limit 12 5 Fast.src625 := Span.submitDirect iso625 Quick.cover625 thin625
#print axioms limit625
def dd626 : Bucket := Quick.dd626
def yy626 : Bucket := Quick.yy626
theorem iso626 : Span.HOK 12 Fast.src626 dd626 [] := by decide +kernel
theorem smallD626 : Tall.Small dd626 := by
  have a : dd626.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY626 : Tall.Small yy626 := by
  have a : yy626.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan626 : Tall.Proof := (.done [1,8,1,1,1,8,8,1,1,1,1,1,1,2,2,2,2,2,8,8,8,4,8,8,8,8,8,4,8,1,1,1,4,1,1,3,1,1,1,2,1,1,1,1,4,1,1,8,1,1,1,8,1,1,8,1,1,1,1,1,1,1,1,1,1,4,8,8,1,8,4,8,8,8,8,8,8,8,1,2,2,2,2,2,2,2,2,1,2,2,2,2,2,1,16,8,8,16,16,1,1,1,8,1,1,8,1,1,16,8,2,1,16,4,2,8,2,8,1,3,1,8,2,1,2,4,8,1,1,1,2,2,2,1,1,8,8,8,1,1,1,2,8,8,1,1,1,4,4,2,4,4,2,4,2,2,4,4,2,2,2,2,2,2,2,2,4,16,1,4,4,1,1,4,1,1,2,4,1,4,1,2,2,2,2,2,1,1,1,2,4,4,2,4,2,2,2,4,4,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,1,1,1,2,2,2,1,1,2,1,1,1,2,2,16,8,1,2,6,4,4,2,4,2,2,8,8,2,2,8,8,8,8,16,4,4,4,4,8,8,1,8,12,8,8,4,8,8,4,4,4,4,4,16,4,4,2,4,4,4,2,6,4,4,4,4,2,4,2,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,2,4,2,2,8,1,2,2,4,4,4,4,8,1,4,4,2])
theorem col626 : Tall.check dd626 (yy626.take 316) 5 plan626 := by decide +kernel
theorem blockx626w0 : Blocked dd626 yy626 5 316 := terminal smallY626 (by decide +kernel) (Tall.checkSound smallD626 _ col626)
theorem thin626 : Thin dd626 yy626 5 := finalRows smallY626 blockx626w0
theorem limit626 : Span.Limit 12 5 Fast.src626 := Span.submitDirect iso626 Quick.cover626 thin626
#print axioms limit626
def dd627 : Bucket := Quick.dd627
def yy627 : Bucket := Quick.yy627
theorem iso627 : Span.HOK 12 Fast.src627 dd627 [] := by decide +kernel
theorem smallD627 : Tall.Small dd627 := by
  have a : dd627.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY627 : Tall.Small yy627 := by
  have a : yy627.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan627 : Tall.Proof := (.done [1,2,2,1,1,1,2,1,1,1,1,2,1,4,1,4,1,1,2,8,1,1,3,1,1,2,8,8,8,8,8,1,1,16,1,8,1,1,1,1,2,2,2,2,1,2,1,2,2,2,2,2,2,1,2,8,8,1,3,1,1,1,1,1,1,1,1,1,8,8,2,1,1,1,1,2,1,1,1,5,1,1,1,1,4,4,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,8,8,8,8,8,1,1,1,2,2,2,2,2,1,4,8,1,4,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,2,2,2,4,8,2,1,2,4,4,1,4,1,8,4,1,4,4,1,1,2,4,4,2,2,1,8,1,4,1,4,4,2,8,1,1,8,8,4,4,1,1,2,2,4,1,1,1,1,4,2,2,2,8,8,1,2,8,8,1,8,4,4,4,4,4,8,8,8,4,8,4,4,2,2,2,4,4,8,1,1,1,1,1,1,4,8,8,4,1,8,8,8,4,4,4,4,4,2,4,4,4,4,4,8,8,8,8,1,1,2,2,4,2,4,2,2,4,1,1,1,1,1,1,2,1,2,4,1,4,1,4,1,1,1,4,1,4,4,4,4,4,4,8,4,4,4,4,4,2,8,4,4,4,4,4,2,2,2,1,1,1,1])
theorem col627 : Tall.check dd627 (yy627.take 300) 5 plan627 := by decide +kernel
theorem blockx627w0 : Blocked dd627 yy627 5 300 := terminal smallY627 (by decide +kernel) (Tall.checkSound smallD627 _ col627)
theorem thin627 : Thin dd627 yy627 5 := finalRows smallY627 blockx627w0
theorem limit627 : Span.Limit 12 5 Fast.src627 := Span.submitDirect iso627 Quick.cover627 thin627
#print axioms limit627
def dd628 : Bucket := Quick.dd628
def yy628 : Bucket := Quick.yy628
theorem iso628 : Span.HOK 12 Fast.src628 dd628 [] := by decide +kernel
theorem smallD628 : Tall.Small dd628 := by
  have a : dd628.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY628 : Tall.Small yy628 := by
  have a : yy628.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan628 : Tall.Proof := (.done [2,2,2,1,16,4,16,2,16,8,1,16,16,16,16,8,1,1,1,1,1,1,1,1,1,1,1,16,1,2,2,2,2,2,4,4,16,1,3,1,1,1,1,1,2,1,2,4,2,4,1,1,1,1,1,2,2,16,16,16,1,1,1,16,2,2,4,1,8,1,8,1,2,1,1,1,1,1,1,8,16,1,3,16,1,2,2,2,16,2,1,1,4,1,1,1,1,1,2,1,2,1,16,1,1,1,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,1,1,4,2,4,4,2,4,4,1,4,4,4,2,2,1,2,4,4,4,1,2,4,8,1,8,8,8,1,16,4,16,4,8,1,1,1,1,5,4,1,4,4,8,1,1,1,8,9,1,1,1,1,4,4,8,1,1,1,1,8,8,1,8,8,8,8,4,1,1,2,8,1,2,1,8,16,1,5,1,1,1,5,1,1,1,1,5,1,1,1,1,1,1,1,1,1,8,1,1,1,1,8,1,16,1,1,1,4,8,16,1,2,16,16,16,16,2,1,1,1,1,4,4,5,1,1,4,1,4,1,1,8,8,1,1,8,1,1,1,8,8,1,1,16,1,1,1,1,1,1,1,1,8,1,1,16,8,16,1,1,16,1,2,8,8,8,4,1,4,16,1,1,1,1,1,16,8,1,1,8,3,2,2,1,2,1,2,1,1,8,8,1,1,1,4,1,1,1,9,1,1,1,1,2,2,8,1,1,1,1,2,1,8,1,2,4,16,16,2,8,16,8,8,16,8,8,8,1,1,8,8,8,8,8,8,1,4,1,16,1,1,8,1,1,1,8,1,8,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,8,16,8,1,8,1,2,4,8,2,2,2,8,8,8,8,8,8,4,4,4,4,4,2,2,6,4,4,2,4,2,2,2,2,4,8,4,8,8,8,8,8,4,4,4,8,8,8,4,4,8,4,4,4,4,8,4,1,2,8,2,2])
theorem col628 : Tall.check dd628 (yy628.take 465) 5 plan628 := by decide +kernel
theorem blockx628w0 : Blocked dd628 yy628 5 465 := terminal smallY628 (by decide +kernel) (Tall.checkSound smallD628 _ col628)
theorem thin628 : Thin dd628 yy628 5 := finalRows smallY628 blockx628w0
theorem limit628 : Span.Limit 12 5 Fast.src628 := Span.submitDirect iso628 Quick.cover628 thin628
#print axioms limit628
def dd629 : Bucket := Quick.dd629
def yy629 : Bucket := Quick.yy629
theorem iso629 : Span.HOK 12 Fast.src629 dd629 [] := by decide +kernel
theorem smallD629 : Tall.Small dd629 := by
  have a : dd629.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY629 : Tall.Small yy629 := by
  have a : yy629.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan629 : Tall.Proof := (.done [1,1,1,1,1,1,2,2,2,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,1,2,2,2,2,2,2,2,2,4,2,1,1,1,2,2,2,2,2,2,2,1,1,1,2,2,2,1,8,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,2,2,2,1,1,1,2,1,1,4,4,4,2,2,2,2,2,2,3,2,1,1,1,2,2,1,1,2,1,2,2,4,4,4,2,2,4,2,4,1,2,4,2,4,4,4,2,4,8,2,4,8,1,2,2,8,8,2,2,1,8,1,1,2,8,1,1,1,1,1,1,1,8,4,2,2,2,2,1,1,1,1,1,1,4,2])
theorem col629 : Tall.check dd629 (yy629.take 171) 5 plan629 := by decide +kernel
theorem blockx629w0 : Blocked dd629 yy629 5 171 := terminal smallY629 (by decide +kernel) (Tall.checkSound smallD629 _ col629)
theorem thin629 : Thin dd629 yy629 5 := finalRows smallY629 blockx629w0
theorem limit629 : Span.Limit 12 5 Fast.src629 := Span.submitDirect iso629 Quick.cover629 thin629
#print axioms limit629
def dd630 : Bucket := Quick.dd630
def yy630 : Bucket := Quick.yy630
theorem iso630 : Span.HOK 12 Fast.src630 dd630 [] := by decide +kernel
theorem smallD630 : Tall.Small dd630 := by
  have a : dd630.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY630 : Tall.Small yy630 := by
  have a : yy630.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan630 : Tall.Proof := (.done [2,18,2,2,2,16,2,2,2,2,16,8,8,2,1,3,1,1,1,16,1,1,1,9,1,1,1,1,1,8,8,8,1,1,2,10,2,2,2,2,2,2,8,2,2,2,2,2,2,8,2,4,4,4,4,1,2,1,8,2,2,16,1,1,8,8,8,8,8,1,2,16,2,16,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,2,1,2,1,1,4,8,1,4,1,1,1,4,2,2,1,8,1,1,2,4,8,2,2,2,2,2,2,8,2,2,2,4,8,8,2,4,1,2,2,2,2,1,2,2,1,1,1,8,2,2,2,4,1,1,1,2,1,1,1,1,1,4,2,2,2,1,4])
theorem col630 : Tall.check dd630 (yy630.take 164) 5 plan630 := by decide +kernel
theorem blockx630w0 : Blocked dd630 yy630 5 164 := terminal smallY630 (by decide +kernel) (Tall.checkSound smallD630 _ col630)
theorem thin630 : Thin dd630 yy630 5 := finalRows smallY630 blockx630w0
theorem limit630 : Span.Limit 12 5 Fast.src630 := Span.submitDirect iso630 Quick.cover630 thin630
#print axioms limit630
def dd631 : Bucket := Quick.dd631
def yy631 : Bucket := Quick.yy631
theorem iso631 : Span.HOK 12 Fast.src631 dd631 [] := by decide +kernel
theorem smallD631 : Tall.Small dd631 := by
  have a : dd631.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY631 : Tall.Small yy631 := by
  have a : yy631.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan631 : Tall.Proof := (.done [4,1,1,1,4,4,4,4,8,2,2,4,1,1,1,2,2,2,8,8,1,1,1,1,4,4,4,4,4,4,4,2,1,4,4,4,4,2,2,1,2,1,4,4,4,1,1,1,2,4,2,4,4,4,4,8,4,8,8,4,1,16,1,1,1,1,1,1,1,16,4,2,2,1,1,1,1,2,1,8,8,2,8,8,8,2,4,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,4,2,2,2,2,2,2,2,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,1,16,8,16,4,8,1,2,1,16,2,8,2,1,2,2])
theorem col631 : Tall.check dd631 (yy631.take 149) 5 plan631 := by decide +kernel
theorem blockx631w0 : Blocked dd631 yy631 5 149 := terminal smallY631 (by decide +kernel) (Tall.checkSound smallD631 _ col631)
theorem thin631 : Thin dd631 yy631 5 := finalRows smallY631 blockx631w0
theorem limit631 : Span.Limit 12 5 Fast.src631 := Span.submitDirect iso631 Quick.cover631 thin631
#print axioms limit631
end Ribbon
