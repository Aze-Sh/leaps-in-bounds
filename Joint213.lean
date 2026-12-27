import Simples
import FamilyLists
import ScreenGroup26
import ScreenGroup27
import ScreenGroup28
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd213 : Bucket := Quick.dd213
def yy213 : Bucket := Quick.yy213
theorem iso213 : Span.HOK 12 Fast.src213 dd213 [] := by decide +kernel
theorem smallD213 : Tall.Small dd213 := by
  have a : dd213.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY213 : Tall.Small yy213 := by
  have a : yy213.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan213 : Tall.Proof := (.done [4,4,4,4,4,2,2,8,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,2,1,2,4,4,4,2,1,2,4,2,1,1,4,4,2,1,1,4,1,4,4,1,1,8,1,4,4,4,1,4,1,2,2,1,1,1,1,2,1,3,1,1,2,1,2,1,2,1,1,2,4,2,2,2,2,2,2,1,1,1,1,1,2,1,2,2,2,2,1,2,2,1,4,4,1,1,2,1,2,2,4,2,1,1,1,1,4,8,8,4,8,2,8,1,1,1,2,2,1,1,1,2,1,1,1,4,4,1,1,1,1,1,1,1,1,1,1,1,2,1])
theorem col213 : Tall.check dd213 (yy213.take 144) 5 plan213 := by decide +kernel
theorem blockx213w0 : Blocked dd213 yy213 5 144 := terminal smallY213 (by decide +kernel) (Tall.checkSound smallD213 _ col213)
theorem thin213 : Thin dd213 yy213 5 := finalRows smallY213 blockx213w0
theorem limit213 : Span.Limit 12 5 Fast.src213 := Span.submitDirect iso213 Quick.cover213 thin213
#print axioms limit213
def dd214 : Bucket := Quick.dd214
def yy214 : Bucket := Quick.yy214
theorem iso214 : Span.HOK 12 Fast.src214 dd214 [] := by decide +kernel
theorem smallD214 : Tall.Small dd214 := by
  have a : dd214.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY214 : Tall.Small yy214 := by
  have a : yy214.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan214 : Tall.Proof := (.done [1,2,2,2,2,2,4,4,2,4,16,2,4,1,8,1,1,2,2,2,2,1,4,1,1,8,1,1,1,2,2,2,1,1,4,4,1,2,1,2,8,1,2,2,1,1,1,8,8,2,4,8,2,2,2,2,2,8,2,1,4,2,1,1,2,1,1,1,1,4,1,8,4,1,4,1,8,1,4,4,1,1,1,1,2,2,1,1,3,1,1,1,1,1,1,1,1,8,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,8,1,1,2,1,1,1,1,1,1,1,2,1,8,1,1,1,1,1,8,1])
theorem col214 : Tall.check dd214 (yy214.take 147) 5 plan214 := by decide +kernel
theorem blockx214w0 : Blocked dd214 yy214 5 147 := terminal smallY214 (by decide +kernel) (Tall.checkSound smallD214 _ col214)
theorem thin214 : Thin dd214 yy214 5 := finalRows smallY214 blockx214w0
theorem limit214 : Span.Limit 12 5 Fast.src214 := Span.submitDirect iso214 Quick.cover214 thin214
#print axioms limit214
def dd215 : Bucket := Quick.dd215
def yy215 : Bucket := Quick.yy215
theorem iso215 : Span.HOK 12 Fast.src215 dd215 [] := by decide +kernel
theorem smallD215 : Tall.Small dd215 := by
  have a : dd215.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY215 : Tall.Small yy215 := by
  have a : yy215.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan215 : Tall.Proof := (.done [1,2,2,2,2,1,2,2,2,2,2,4,2,2,2,2,2,4,1,2,2,2,2,2,2,4,2,2,1,1,8,2,2,4,4,8,1,2,2,4,2,2,2,2,2,2,2,2,2,2,1,1,4,1,2,4,1,1,3,2,1,2,2,1,1,2,1,1,2,1,1,1,1,4,1,4,4,2,4,2,2,2,2,2,2,1,2,2,1,4,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,8,2,2,2,2])
theorem col215 : Tall.check dd215 (yy215.take 110) 5 plan215 := by decide +kernel
theorem blockx215w0 : Blocked dd215 yy215 5 110 := terminal smallY215 (by decide +kernel) (Tall.checkSound smallD215 _ col215)
theorem thin215 : Thin dd215 yy215 5 := finalRows smallY215 blockx215w0
theorem limit215 : Span.Limit 12 5 Fast.src215 := Span.submitDirect iso215 Quick.cover215 thin215
#print axioms limit215
def dd216 : Bucket := Quick.dd216
def yy216 : Bucket := Quick.yy216
theorem iso216 : Span.HOK 12 Fast.src216 dd216 [] := by decide +kernel
theorem smallD216 : Tall.Small dd216 := by
  have a : dd216.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY216 : Tall.Small yy216 := by
  have a : yy216.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan216 : Tall.Proof := (.done [1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,4,2,4,2,8,1,1,2,1,1,1,1,1,1,2,2,2,2,2,4,1,2,2,1,2,2,1,4,2,2,1,4,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,1,4,1,4,1,4,4,4,4,4,4,4,1,4,4,1,2,2,2,2,2,2,2,2,2,1,1,4,2,2,2,2,4,4,4,4,1])
theorem col216 : Tall.check dd216 (yy216.take 121) 5 plan216 := by decide +kernel
theorem blockx216w0 : Blocked dd216 yy216 5 121 := terminal smallY216 (by decide +kernel) (Tall.checkSound smallD216 _ col216)
theorem thin216 : Thin dd216 yy216 5 := finalRows smallY216 blockx216w0
theorem limit216 : Span.Limit 12 5 Fast.src216 := Span.submitDirect iso216 Quick.cover216 thin216
#print axioms limit216
def dd217 : Bucket := Quick.dd217
def yy217 : Bucket := Quick.yy217
theorem iso217 : Span.HOK 12 Fast.src217 dd217 [] := by decide +kernel
theorem smallD217 : Tall.Small dd217 := by
  have a : dd217.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY217 : Tall.Small yy217 := by
  have a : yy217.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan217 : Tall.Proof := (.done [1,1,8,2,4,2,4,2,8,4,2,2,8,8,8,4,2,8,2,4,2,4,4,1,4,4,1,2,4,4,2,2,2,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,1,8,2,4,2,2,2,1,8,8,4,2,4,2,8,2,4,4,1,1,1,1,8,2,2])
theorem col217 : Tall.check dd217 (yy217.take 82) 5 plan217 := by decide +kernel
theorem blockx217w0 : Blocked dd217 yy217 5 82 := terminal smallY217 (by decide +kernel) (Tall.checkSound smallD217 _ col217)
theorem thin217 : Thin dd217 yy217 5 := finalRows smallY217 blockx217w0
theorem limit217 : Span.Limit 12 5 Fast.src217 := Span.submitDirect iso217 Quick.cover217 thin217
#print axioms limit217
def dd218 : Bucket := Quick.dd218
def yy218 : Bucket := Quick.yy218
theorem iso218 : Span.HOK 12 Fast.src218 dd218 [] := by decide +kernel
theorem smallD218 : Tall.Small dd218 := by
  have a : dd218.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY218 : Tall.Small yy218 := by
  have a : yy218.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan218 : Tall.Proof := (.done [1,2,2,8,2,2,1,1,16,2,2,2,2,2,4,1,2,16,2,4,4,4,2,4,2,2,1,4,2,2,4,4,4,2,2,4,4,1,1,4,4,1,1,1,8,8,8,8,4,4,2,8,2,8,8,8,8,1,1,4,4,4,4,8,8,1,1,1,1,1,1,1,3,1,1,2,1,1,3,1,1,2,1,1,1,1,2,2,10,2,2,1,2,1,2,1,2,1,1,3,1,1,1,1,1,2,1,1,2,2,2,2,16,2,10,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,3,1,16,8,1,1,8,8,4,2,1,1,2,1,2,2,1,2,1,2,1,2,1,1,1,1,1,1,2,16,2,2,2,2,2,1,1,1,1,16,2,1,3,1,1,1,8,16,2,2,16,2,2,2,1,2,1,2,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,1,16,1,1,1,16,1,1,16,1,8,1,1,1,1,1,1,2,2,1,1,1,1,1,8,2,2,1,2,8,1,1,1,2,1,1,1])
theorem col218 : Tall.check dd218 (yy218.take 245) 5 plan218 := by decide +kernel
theorem blockx218w0 : Blocked dd218 yy218 5 245 := terminal smallY218 (by decide +kernel) (Tall.checkSound smallD218 _ col218)
theorem thin218 : Thin dd218 yy218 5 := finalRows smallY218 blockx218w0
theorem limit218 : Span.Limit 12 5 Fast.src218 := Span.submitDirect iso218 Quick.cover218 thin218
#print axioms limit218
def dd219 : Bucket := Quick.dd219
def yy219 : Bucket := Quick.yy219
theorem iso219 : Span.HOK 12 Fast.src219 dd219 [] := by decide +kernel
theorem smallD219 : Tall.Small dd219 := by
  have a : dd219.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY219 : Tall.Small yy219 := by
  have a : yy219.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan219 : Tall.Proof := (.done [1,3,1,1,1,1,1,1,1,1,2,2,2,8,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,4,8,1,1,1,1,1,1,4,8,8,8,8,1,4,1,1,1,1,1,2,1,1,1,2,2,2,2,2,1,1,1,1,2,8,2,1,1,1,1,1,1,1,2,4,2,2,4,4,4,4,4,4,4,4,4,4,4,4,2,2,4,4,4,4,1,1,1,4,4,2,1,2,2,2,2,2,2,1,2,4,1,1,4,4,4,1,2,2,2,2,1,1,1,1,8,4,1,1,1,1,1,1,1,4,1,1,4,4,1,4,2,2,2,2,2])
theorem col219 : Tall.check dd219 (yy219.take 152) 5 plan219 := by decide +kernel
theorem blockx219w0 : Blocked dd219 yy219 5 152 := terminal smallY219 (by decide +kernel) (Tall.checkSound smallD219 _ col219)
theorem thin219 : Thin dd219 yy219 5 := finalRows smallY219 blockx219w0
theorem limit219 : Span.Limit 12 5 Fast.src219 := Span.submitDirect iso219 Quick.cover219 thin219
#print axioms limit219
def dd220 : Bucket := Quick.dd220
def yy220 : Bucket := Quick.yy220
theorem iso220 : Span.HOK 12 Fast.src220 dd220 [] := by decide +kernel
theorem smallD220 : Tall.Small dd220 := by
  have a : dd220.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY220 : Tall.Small yy220 := by
  have a : yy220.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan220 : Tall.Proof := (.done [2,1,2,1,1,1,2,2,2,1,2,2,1,2,2,2,2,1,2,1,2,2,4,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,4,2,2,1,2,4,2,2,2,1,8,1,4,4,4,4,4,8,1,8,2,1,1,1,2,2,2,2,1,2,2,4,1,1,1,1,1,1,4,8,1,4,1,4,4,4,4,4,4,4,4,4,1,1,2,4,1,1])
theorem col220 : Tall.check dd220 (yy220.take 96) 5 plan220 := by decide +kernel
theorem blockx220w0 : Blocked dd220 yy220 5 96 := terminal smallY220 (by decide +kernel) (Tall.checkSound smallD220 _ col220)
theorem thin220 : Thin dd220 yy220 5 := finalRows smallY220 blockx220w0
theorem limit220 : Span.Limit 12 5 Fast.src220 := Span.submitDirect iso220 Quick.cover220 thin220
#print axioms limit220
def dd221 : Bucket := Quick.dd221
def yy221 : Bucket := Quick.yy221
theorem iso221 : Span.HOK 12 Fast.src221 dd221 [] := by decide +kernel
theorem smallD221 : Tall.Small dd221 := by
  have a : dd221.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY221 : Tall.Small yy221 := by
  have a : yy221.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan221 : Tall.Proof := (.done [2,2,2,1,2,4,1,1,2,4,2,4,1,1,2,4,1,4,2,1,1,4,1,1,4,1,4,1,4,1,1,1,4,2,1,1,1,1,2,2,2,2,1,1,2,1,1,8,1,1,2,2,1,2,1,1,2,2,2,2,2,2,2,1,2,4,2,1,4,1,2,1,1,1,2,1,2,2])
theorem col221 : Tall.check dd221 (yy221.take 78) 5 plan221 := by decide +kernel
theorem blockx221w0 : Blocked dd221 yy221 5 78 := terminal smallY221 (by decide +kernel) (Tall.checkSound smallD221 _ col221)
theorem thin221 : Thin dd221 yy221 5 := finalRows smallY221 blockx221w0
theorem limit221 : Span.Limit 12 5 Fast.src221 := Span.submitDirect iso221 Quick.cover221 thin221
#print axioms limit221
def dd222 : Bucket := Quick.dd222
def yy222 : Bucket := Quick.yy222
theorem iso222 : Span.HOK 12 Fast.src222 dd222 [] := by decide +kernel
theorem smallD222 : Tall.Small dd222 := by
  have a : dd222.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY222 : Tall.Small yy222 := by
  have a : yy222.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan222 : Tall.Proof := (.done [2,1,2,4,2,1,2,4,2,2,1,4,2,2,1,2,1,1,1,1,2,2,4,2,2,4,2,4,2,2,2,1,1,1])
theorem col222 : Tall.check dd222 (yy222.take 34) 5 plan222 := by decide +kernel
theorem blockx222w0 : Blocked dd222 yy222 5 34 := terminal smallY222 (by decide +kernel) (Tall.checkSound smallD222 _ col222)
theorem thin222 : Thin dd222 yy222 5 := finalRows smallY222 blockx222w0
theorem limit222 : Span.Limit 12 5 Fast.src222 := Span.submitDirect iso222 Quick.cover222 thin222
#print axioms limit222
def dd223 : Bucket := Quick.dd223
def yy223 : Bucket := Quick.yy223
theorem iso223 : Span.HOK 12 Fast.src223 dd223 [] := by decide +kernel
theorem smallD223 : Tall.Small dd223 := by
  have a : dd223.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY223 : Tall.Small yy223 := by
  have a : yy223.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan223 : Tall.Proof := (.done [4,1,2,1,2,1,1,2,2,2,4,4,4,2,1,2,1,2,2,1,1,1,2,2,2,2,2,2,2,1,4,1,2,2,2,2,2,4,1,2,2,2,2,4,2,2,1,1,2,1,1,4,1,1,2,2,2,2,1,1,4,1,1,1,1,1,1,1,1,4,1,2,2,4,4,4,1,4,2,4,1,1,1,2,2,2,2,1,1,1,1,2,2,1,1,1,4,1,4,4,2,2,2,1,1,8,8,8,2,8,4,1,1,2,4,1,1,4,4,4])
theorem col223 : Tall.check dd223 (yy223.take 120) 5 plan223 := by decide +kernel
theorem blockx223w0 : Blocked dd223 yy223 5 120 := terminal smallY223 (by decide +kernel) (Tall.checkSound smallD223 _ col223)
theorem thin223 : Thin dd223 yy223 5 := finalRows smallY223 blockx223w0
theorem limit223 : Span.Limit 12 5 Fast.src223 := Span.submitDirect iso223 Quick.cover223 thin223
#print axioms limit223
def dd224 : Bucket := Quick.dd224
def yy224 : Bucket := Quick.yy224
theorem iso224 : Span.HOK 12 Fast.src224 dd224 [] := by decide +kernel
theorem smallD224 : Tall.Small dd224 := by
  have a : dd224.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY224 : Tall.Small yy224 := by
  have a : yy224.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan224 : Tall.Proof := (.done [4,4,4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,4,4,4,1,4,1,1,1,1,1,1,1,4,4,2,2,2,8,1,8,2,1,1,1,2,4,2,2,2,2,2,2,4,4,2,2,3,2,2,2,1,2,1,1,4,2,2,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1,1,1,2,2,2,4,2,2])
theorem col224 : Tall.check dd224 (yy224.take 88) 5 plan224 := by decide +kernel
theorem blockx224w0 : Blocked dd224 yy224 5 88 := terminal smallY224 (by decide +kernel) (Tall.checkSound smallD224 _ col224)
theorem thin224 : Thin dd224 yy224 5 := finalRows smallY224 blockx224w0
theorem limit224 : Span.Limit 12 5 Fast.src224 := Span.submitDirect iso224 Quick.cover224 thin224
#print axioms limit224
end Ribbon
