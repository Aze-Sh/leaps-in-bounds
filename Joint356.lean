import Simples
import FamilyLists
import ScreenGroup44
import ScreenGroup45
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd356 : Bucket := Quick.dd356
def yy356 : Bucket := Quick.yy356
theorem iso356 : Span.HOK 12 Fast.src356 dd356 [] := by decide +kernel
theorem smallD356 : Tall.Small dd356 := by
  have a : dd356.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY356 : Tall.Small yy356 := by
  have a : yy356.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan356 : Tall.Proof := (.done [1,16,16,16,4,4,8,16,16,4,16,4,1,16,1,2,2,2,2,2,1,8,2,2,2,2,2,4,16,4,16,4,4,4,4,4,2,2,2,4,4,2,1,4,8,8,8,16,1,1,1,16,1,1,16,16,16,1,4,4,4,16,2,4,16,4,4,16,16,16,2,4,8,16,16,16,1,16,1,16,16,4,16,4,1,1,4,12,4,4,8,4,4,16,4,4,4,4,4,4,4,16,4,4,4,12,4,4,4,4,4,4,4,4,4,4,1,1,1,16,4,2,6,4,4,2,4,4,1,2,8,2,4,2,2,2,2,2,3,4,4,1,1,1,1,2,4,4,1,1,2,1,2,2,2,2,2,1,16,20,4,16,4,4,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,16,4,20,16,16,4,4,4,4,2,16,2,2,4,4,4,16,4,4,4,4,4,4,4,4,4,4,4,4,4,16,4,2,4,4,8,2,2,8,8,8,4,4,12,4,4,4,4,4,4,4,4,4,8,4,4,16,8,2,16,16,16,1,4,4,4,4,4,8,4,4,4,8,4,16,4,4,4,4,4,4,4,1,8,2,4,4,4,4,4,4,1,4])
theorem col356 : Tall.check dd356 (yy356.take 272) 5 plan356 := by decide +kernel
theorem blockx356w0 : Blocked dd356 yy356 5 272 := terminal smallY356 (by decide +kernel) (Tall.checkSound smallD356 _ col356)
theorem thin356 : Thin dd356 yy356 5 := finalRows smallY356 blockx356w0
theorem limit356 : Span.Limit 12 5 Fast.src356 := Span.submitDirect iso356 Quick.cover356 thin356
#print axioms limit356
def dd357 : Bucket := Quick.dd357
def yy357 : Bucket := Quick.yy357
theorem iso357 : Span.HOK 12 Fast.src357 dd357 [] := by decide +kernel
theorem smallD357 : Tall.Small dd357 := by
  have a : dd357.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY357 : Tall.Small yy357 := by
  have a : yy357.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan357 : Tall.Proof := (.done [2,2,2,4,4,4,2,2,2,2,1,2,2,1,2,2,2,4,4,2,2,1,8,4,8,4,1,1,1,2,2,2,2,4,4,1,2,4,2,1,2,4,1,1,2,4,2,1,1,1,1,1,1,1,4,4,4,8,4,2,1])
theorem col357 : Tall.check dd357 (yy357.take 61) 5 plan357 := by decide +kernel
theorem blockx357w0 : Blocked dd357 yy357 5 61 := terminal smallY357 (by decide +kernel) (Tall.checkSound smallD357 _ col357)
theorem thin357 : Thin dd357 yy357 5 := finalRows smallY357 blockx357w0
theorem limit357 : Span.Limit 12 5 Fast.src357 := Span.submitDirect iso357 Quick.cover357 thin357
#print axioms limit357
def dd358 : Bucket := Quick.dd358
def yy358 : Bucket := Quick.yy358
theorem iso358 : Span.HOK 12 Fast.src358 dd358 [] := by decide +kernel
theorem smallD358 : Tall.Small dd358 := by
  have a : dd358.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY358 : Tall.Small yy358 := by
  have a : yy358.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan358 : Tall.Proof := (.done [4,4,4,1,1,4,4,4,1,1,2,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,4,4,2,2,2,1,3,1,1,1,4,4,1,4,1,1,1,2,2,2,3,1,2,2,16,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,16,2,2,1,8,8,8,1,2,1,8,8,16,2,8,2,2,8,8,2,8,8,8,8,8,1,2,1,8,2,3,1,1,2,2,2,1,1,1,1,1,3,1,3,1,2,3,1,1,1,2,1,1,1,1,1,2,1,2,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,8,2,2,1,1,8,8,1,1,1,8,8,8,8,1,1,1,1,1,8,8,1,1,1,2,8,8,8,1,1,8,1,1,1,1,4,4,4,1,1,1,1,4,4,1,1,1,1,1,1,4,1,4,1,4,4,2,1,1,8,2,1,4,4,4,4,4,1,1,1,4,1,1,16,8,1,1,1,1,8,8])
theorem col358 : Tall.check dd358 (yy358.take 237) 5 plan358 := by decide +kernel
theorem blockx358w0 : Blocked dd358 yy358 5 237 := terminal smallY358 (by decide +kernel) (Tall.checkSound smallD358 _ col358)
theorem thin358 : Thin dd358 yy358 5 := finalRows smallY358 blockx358w0
theorem limit358 : Span.Limit 12 5 Fast.src358 := Span.submitDirect iso358 Quick.cover358 thin358
#print axioms limit358
def dd359 : Bucket := Quick.dd359
def yy359 : Bucket := Quick.yy359
theorem iso359 : Span.HOK 12 Fast.src359 dd359 [] := by decide +kernel
theorem smallD359 : Tall.Small dd359 := by
  have a : dd359.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY359 : Tall.Small yy359 := by
  have a : yy359.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan359 : Tall.Proof := (.done [1,4,2,2,8,2,4,1,1,1,1,1,1,1,1,2,1,2,1,1,1,2,2,4,4,1,1,2,2,1,1,1,1,2,1,1,2,1,2,4,4,2,1,4,4,4,4,4,4,4,2,2,2,2,2,2,2,1,1,2,2,2])
theorem col359 : Tall.check dd359 (yy359.take 62) 5 plan359 := by decide +kernel
theorem blockx359w0 : Blocked dd359 yy359 5 62 := terminal smallY359 (by decide +kernel) (Tall.checkSound smallD359 _ col359)
theorem thin359 : Thin dd359 yy359 5 := finalRows smallY359 blockx359w0
theorem limit359 : Span.Limit 12 5 Fast.src359 := Span.submitDirect iso359 Quick.cover359 thin359
#print axioms limit359
def dd360 : Bucket := Quick.dd360
def yy360 : Bucket := Quick.yy360
theorem iso360 : Span.HOK 12 Fast.src360 dd360 [] := by decide +kernel
theorem smallD360 : Tall.Small dd360 := by
  have a : dd360.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY360 : Tall.Small yy360 := by
  have a : yy360.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan360 : Tall.Proof := (.done [2,4,4,2,2,4,2,2,2,2,16,4,4,4,4,4,2,1,4,2,4,4,4,2,2,2,8,8,4,2,8,2,2,2,4,2,2,2,4,2,1,1,4,2,2,2,2,16,1,1,4,4,4,8,8,8,8,4,4,4,4,8,16,2,4,4,16,1,1,1,2,1,2,2,1,1,16,8,1,4,1,4,4,1,1,8,1,1,1,8,8,8,8,8,1])
theorem col360 : Tall.check dd360 (yy360.take 95) 5 plan360 := by decide +kernel
theorem blockx360w0 : Blocked dd360 yy360 5 95 := terminal smallY360 (by decide +kernel) (Tall.checkSound smallD360 _ col360)
theorem thin360 : Thin dd360 yy360 5 := finalRows smallY360 blockx360w0
theorem limit360 : Span.Limit 12 5 Fast.src360 := Span.submitDirect iso360 Quick.cover360 thin360
#print axioms limit360
def dd361 : Bucket := Quick.dd361
def yy361 : Bucket := Quick.yy361
theorem iso361 : Span.HOK 12 Fast.src361 dd361 [] := by decide +kernel
theorem smallD361 : Tall.Small dd361 := by
  have a : dd361.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY361 : Tall.Small yy361 := by
  have a : yy361.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan361 : Tall.Proof := (.done [4,4,4,4,4,4,4,1,4,1,4,4,2,2,2,8,2,2,4,2,4,4,2,4,4,4,8,1,8,8,4,2,2,8,2,4,4,4,4,4,8,4,8,4,4,4,4,2,4,4,1,2,2,1,3,1,1,2,1,2,1,1,2,1,1,1,2,2,1,2,1,1,1,1,1,1,8,4,2,2,1,1,1,1,1,1,1,1,2,1,4,4,2,2,2,2,4,2,2,4,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,8,2,1,1,2,8,4,2,4,2,1,1,1,1,1,1,1,1,4,8,1,8,4,1,2,2,1,1,1,1,1,8,1,1,2,2,1,1,1,1,2,1,2,1,1,8])
theorem col361 : Tall.check dd361 (yy361.take 163) 5 plan361 := by decide +kernel
theorem blockx361w0 : Blocked dd361 yy361 5 163 := terminal smallY361 (by decide +kernel) (Tall.checkSound smallD361 _ col361)
theorem thin361 : Thin dd361 yy361 5 := finalRows smallY361 blockx361w0
theorem limit361 : Span.Limit 12 5 Fast.src361 := Span.submitDirect iso361 Quick.cover361 thin361
#print axioms limit361
def dd362 : Bucket := Quick.dd362
def yy362 : Bucket := Quick.yy362
theorem iso362 : Span.HOK 12 Fast.src362 dd362 [] := by decide +kernel
theorem smallD362 : Tall.Small dd362 := by
  have a : dd362.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY362 : Tall.Small yy362 := by
  have a : yy362.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan362 : Tall.Proof := (.done [1,2,2,2,2,2,2,4,4,4,4,4,2,4,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4,2,4,4,4,4,4,2,4,4,4,2,2,4,2,2,2,2,4,4,2,1,2,1,1,4,2,2,1,1,1,2,1,8,2,2,2,4,2,16,16,4,2,1,1,1,4,4,2,2,1,2,8,8,1,2,8,4,4,2,4,2,4,8,1,4,4,4,4,4,8,4,8,1,1,1,1,1,1,8,1,1,8,1,1,1,1,8,16,2,2,8,8,8,1,8,8,8,1,8,1,1,1,2,1,8,1,8,8,8,8,1,1,1,8,1,1,1,4,2,4,8,8,2,1,1,8,1,1,1,2,2,2,1,8,1,4,1,2,1,4,1,1,2,8,2,8,4,4,2,2,2,4,8,1,4,1,8,8,8])
theorem col362 : Tall.check dd362 (yy362.take 203) 5 plan362 := by decide +kernel
theorem blockx362w0 : Blocked dd362 yy362 5 203 := terminal smallY362 (by decide +kernel) (Tall.checkSound smallD362 _ col362)
theorem thin362 : Thin dd362 yy362 5 := finalRows smallY362 blockx362w0
theorem limit362 : Span.Limit 12 5 Fast.src362 := Span.submitDirect iso362 Quick.cover362 thin362
#print axioms limit362
def dd363 : Bucket := Quick.dd363
def yy363 : Bucket := Quick.yy363
theorem iso363 : Span.HOK 12 Fast.src363 dd363 [] := by decide +kernel
theorem smallD363 : Tall.Small dd363 := by
  have a : dd363.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY363 : Tall.Small yy363 := by
  have a : yy363.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan363 : Tall.Proof := (.done [4,1,4,4,4,1,1,4,1,4,4,4,4,1,2,2,2,2,2,2,2,2,2,2,1,3,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,2,16,16,2,2,4,4,1,3,1,2,2,2,2,1,2,2,2,2,8,1,8,8,8,2,16,4,1,1,1,8,8,8,1,1,8,8,4,16,4,2,1,16,1,1,1,2,2,1,16,16,16,1,1,3,2,2,1,2,2,1,2,1,2,2,2,1,4,16,8,1,2,2,2,2,2,16,1,1,8,8,8,1,8,16,1,1,1,8,1,1])
theorem col363 : Tall.check dd363 (yy363.take 132) 5 plan363 := by decide +kernel
theorem blockx363w0 : Blocked dd363 yy363 5 132 := terminal smallY363 (by decide +kernel) (Tall.checkSound smallD363 _ col363)
theorem thin363 : Thin dd363 yy363 5 := finalRows smallY363 blockx363w0
theorem limit363 : Span.Limit 12 5 Fast.src363 := Span.submitDirect iso363 Quick.cover363 thin363
#print axioms limit363
def dd364 : Bucket := Quick.dd364
def yy364 : Bucket := Quick.yy364
theorem iso364 : Span.HOK 12 Fast.src364 dd364 [] := by decide +kernel
theorem smallD364 : Tall.Small dd364 := by
  have a : dd364.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY364 : Tall.Small yy364 := by
  have a : yy364.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan364 : Tall.Proof := (.done [1,1,2,2,1,1,1,1,1,1,1,2,2,2,1,1,1,2,1,1,1,1,2,1,1,4,4,8,2,1,4,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,4,2,2,2,4,2,2,2,2,2,1,2,1,4,4,4,4,1,1,1,2,1,4,4,1,4,2,2,1,4,4,4,4,4])
theorem col364 : Tall.check dd364 (yy364.take 80) 5 plan364 := by decide +kernel
theorem blockx364w0 : Blocked dd364 yy364 5 80 := terminal smallY364 (by decide +kernel) (Tall.checkSound smallD364 _ col364)
theorem thin364 : Thin dd364 yy364 5 := finalRows smallY364 blockx364w0
theorem limit364 : Span.Limit 12 5 Fast.src364 := Span.submitDirect iso364 Quick.cover364 thin364
#print axioms limit364
def dd365 : Bucket := Quick.dd365
def yy365 : Bucket := Quick.yy365
theorem iso365 : Span.HOK 12 Fast.src365 dd365 [] := by decide +kernel
theorem smallD365 : Tall.Small dd365 := by
  have a : dd365.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY365 : Tall.Small yy365 := by
  have a : yy365.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan365 : Tall.Proof := (.done [1,1,4,1,1,1,2,2,2,1,1,4,2,2,2,4,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,2,1,1,1,1,1,4,4,4,1,1,1,4,1,2,2,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2,1,4,1,2,2,2,2,1,2,2,4,2,2,1,1,2,2,2,1,1,1,1,2,2,2,2,2,2,2,2])
theorem col365 : Tall.check dd365 (yy365.take 156) 5 plan365 := by decide +kernel
theorem blockx365w0 : Blocked dd365 yy365 5 156 := terminal smallY365 (by decide +kernel) (Tall.checkSound smallD365 _ col365)
theorem thin365 : Thin dd365 yy365 5 := finalRows smallY365 blockx365w0
theorem limit365 : Span.Limit 12 5 Fast.src365 := Span.submitDirect iso365 Quick.cover365 thin365
#print axioms limit365
def dd366 : Bucket := Quick.dd366
def yy366 : Bucket := Quick.yy366
theorem iso366 : Span.HOK 12 Fast.src366 dd366 [] := by decide +kernel
theorem smallD366 : Tall.Small dd366 := by
  have a : dd366.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY366 : Tall.Small yy366 := by
  have a : yy366.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan366 : Tall.Proof := (.done [1,1,1,1,1,8,1,2,2,4,1,2,8,2,8,8,2,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,1,4,1,8,1,1,2,4,4,1,1,4,4,4,4,2,2,4,1,4,2,1,1,4,1,1,4,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,4,2,2,2,2,2,2,2,2,2,2,4,4,1,4,2,2,2,2,2,2,2,2,4,2,2,2,2,2,2,8,1,1,4,1,1,2,2,2,2,4,1,4,4,2,2,2])
theorem col366 : Tall.check dd366 (yy366.take 123) 5 plan366 := by decide +kernel
theorem blockx366w0 : Blocked dd366 yy366 5 123 := terminal smallY366 (by decide +kernel) (Tall.checkSound smallD366 _ col366)
theorem thin366 : Thin dd366 yy366 5 := finalRows smallY366 blockx366w0
theorem limit366 : Span.Limit 12 5 Fast.src366 := Span.submitDirect iso366 Quick.cover366 thin366
#print axioms limit366
def dd367 : Bucket := Quick.dd367
def yy367 : Bucket := Quick.yy367
theorem iso367 : Span.HOK 12 Fast.src367 dd367 [] := by decide +kernel
theorem smallD367 : Tall.Small dd367 := by
  have a : dd367.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY367 : Tall.Small yy367 := by
  have a : yy367.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan367 : Tall.Proof := (.done [2,4,1,1,4,2,1,2,2,2,2,2,2,2,2,4,2,2,2,2,2,2,2,1,2,4,8,8,2,1,8,1,2,2,2,8,1,2,2,1,8,4,2,2,8,4,1,2,4,1])
theorem col367 : Tall.check dd367 (yy367.take 50) 5 plan367 := by decide +kernel
theorem blockx367w0 : Blocked dd367 yy367 5 50 := terminal smallY367 (by decide +kernel) (Tall.checkSound smallD367 _ col367)
theorem thin367 : Thin dd367 yy367 5 := finalRows smallY367 blockx367w0
theorem limit367 : Span.Limit 12 5 Fast.src367 := Span.submitDirect iso367 Quick.cover367 thin367
#print axioms limit367
end Ribbon
