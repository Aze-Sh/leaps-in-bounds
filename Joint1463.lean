import Simples
import FamilyLists
import ScreenGroup182
import ScreenGroup183
import ScreenGroup184
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1463 : Bucket := Quick.dd1463
def yy1463 : Bucket := Quick.yy1463
theorem iso1463 : Span.HOK 12 Fast.src1463 dd1463 [] := by decide +kernel
theorem smallD1463 : Tall.Small dd1463 := by
  have a : dd1463.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1463 : Tall.Small yy1463 := by
  have a : yy1463.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1463 : Tall.Proof := (.done [1,3,1,1,8,1,8,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,16,16,1,1,3,1,1,1,16,1,8,8,1,1,1,1,1,1,1,1,1,2,2,2,1,1,4,8,8,1,1,8,1,1,3,1,1,1,1,1,1,8,16,1,1,2,1,1,1,1,1,8,8,1,1,1,1,1,2,1,2,1,1,2,2,2,8,2,1,1,4,2,1,4,1,8,16,2,1,1,1,2,2,2,8,2,2,1,2,3,1,1,1,16,1,1,1,1,1,1,1,2,3,16,1,16,16,1,1,1,1,1,1,1,1,1,2,1,16,2,3,1,16,16,16,1,1,1,2,1,2,3,1,2,8,16,1,1,2,16,2,1,1,1,2,2,1,1,2,1,2,1,1,2,1,16,1,2,2,2,2,2,4,1,1,4,1,4,1,1,1,1,1,1,2,1,1,1,1,2,1,3,1,1,1,1,1,1,1,2,8,1,2,1,1,1,1,1,1,1,1,1,1,1,1,4,8,4,2,4,4,2,4,4,1,4,2,8,4,1,2,2,2,1,1,8,8,8,1,1,1,1,8,1,1,16,1,1,2,1,2,1,1,1,1,2,2,2,1,1,2,8,2,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,4,1,2,2,2,2,8,2,8,8,8,1,1,16,2,4,1,1,1,2,4,1])
theorem col1463 : Tall.check dd1463 (yy1463.take 314) 5 plan1463 := by decide +kernel
theorem blockx1463w0 : Blocked dd1463 yy1463 5 314 := terminal smallY1463 (by decide +kernel) (Tall.checkSound smallD1463 _ col1463)
theorem thin1463 : Thin dd1463 yy1463 5 := finalRows smallY1463 blockx1463w0
theorem limit1463 : Span.Limit 12 5 Fast.src1463 := Span.submitDirect iso1463 Quick.cover1463 thin1463
#print axioms limit1463
def dd1464 : Bucket := Quick.dd1464
def yy1464 : Bucket := Quick.yy1464
theorem iso1464 : Span.HOK 12 Fast.src1464 dd1464 [] := by decide +kernel
theorem smallD1464 : Tall.Small dd1464 := by
  have a : dd1464.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1464 : Tall.Small yy1464 := by
  have a : yy1464.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1464 : Tall.Proof := (.done [2,2,2,8,8,8,2,8,4,8,4,8,2,4,4,4,4,1,3,1,1,8,1,2,2,2,1,2,8,2,1,3,2,1,8,1,1,2,2,4,8,2,2,4,4,2,2,4,4,2,4,4,2,2,2,2,4,4,4,8,8,8,8,1,3,8,1,8,1,1,2,16,1,8,2,8,2,2,1,4,4,16,2,2,2,2,2,2,2,1,1,8,8,4,4,4,4,2,2,2,8,2,4,12,4,8,4,4,4,4,4,2,4,1,1,4,4,2,4,2,2,2,2,2,8,1,4,4,4,4,4,4,2,2,2,4,8,4,4,4,4,2,4,2,8,4,4,4,1,4,4,1,4,4,4,4,4,4,1,2,2,2,4,2,2,4,1,2,2,8,2,1,4,4,1,1,1,1,4,4,2,4,16,4,4,4,4,4,4,2,2,4,2,2,4,4,1,2,2,2,1,2,2,4,8,1,2,2,2,1,1,16,16,4,2,16,16,16,2,8,8,16,16,16,2,2,1,1,1,8,2,2,16,1,16,16,16,2,4,1,1])
theorem col1464 : Tall.check dd1464 (yy1464.take 241) 5 plan1464 := by decide +kernel
theorem blockx1464w0 : Blocked dd1464 yy1464 5 241 := terminal smallY1464 (by decide +kernel) (Tall.checkSound smallD1464 _ col1464)
theorem thin1464 : Thin dd1464 yy1464 5 := finalRows smallY1464 blockx1464w0
theorem limit1464 : Span.Limit 12 5 Fast.src1464 := Span.submitDirect iso1464 Quick.cover1464 thin1464
#print axioms limit1464
def dd1465 : Bucket := Quick.dd1465
def yy1465 : Bucket := Quick.yy1465
theorem iso1465 : Span.HOK 12 Fast.src1465 dd1465 [] := by decide +kernel
theorem smallD1465 : Tall.Small dd1465 := by
  have a : dd1465.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1465 : Tall.Small yy1465 := by
  have a : yy1465.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1465 : Tall.Proof := (.done [8,4,8,1,8,4,8,4,8,8,4,4,4,4,1,4,1,8,8,1,4,4,4,4,8,4,2,4,1,1,4,4,4,2,2,1,3,2,2,2,2,1,2,2,2,1,2,4,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,4,4,12,8,4,4,2,4,8,4,8,4,2,2,4,4,2,2,2,2,2,6,2,4,2,2,2,2,2,4,4,2,2,2,8,4,2,2,2,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,8,4,16,4,12,4,4,4,4,4,4,4,4,4,2,4,2,2,1,4,8,4,4,1,1,17,1,1,1,1,1,8,16,16,16,2,6,2,2,2,8,8,4,4,4,8,4,2,16,16,2,2,8,2,2,2,1,4,4,1,1,4,2,1,4,4,4,2,2,2,1,4,4,1,2,4,4,1,1,2,16,4,4,2,2,1,8,2,2,1,4,2,2,1,2,2,4,2,4,6,2,2,8,4,2,4,4,4,4,2,2,2,16,8,4,8,8,8,4,4,4,4,4,4,4,12,4,8,4,8,4,4,4,8,1,8,4,4,1,5,1,1,1,1,4,8,4,4,4,4,1,1,4,8,2,4,4,8,4,4,2,2,1,4,4,8,1,2,2,2,2,1,2,4,2,2,4,2,2,2,2,4,4,2,2,2,2,6,2,2,2,2,2,2,2,2,2,2,2,4,4,2,16,4,4,8,4,4,2,4,1,2,2,2,2,2,1,8,2,4,8,1,2,2,2,2,2,4])
theorem col1465 : Tall.check dd1465 (yy1465.take 347) 5 plan1465 := by decide +kernel
theorem blockx1465w0 : Blocked dd1465 yy1465 5 347 := terminal smallY1465 (by decide +kernel) (Tall.checkSound smallD1465 _ col1465)
theorem thin1465 : Thin dd1465 yy1465 5 := finalRows smallY1465 blockx1465w0
theorem limit1465 : Span.Limit 12 5 Fast.src1465 := Span.submitDirect iso1465 Quick.cover1465 thin1465
#print axioms limit1465
def dd1466 : Bucket := Quick.dd1466
def yy1466 : Bucket := Quick.yy1466
theorem iso1466 : Span.HOK 12 Fast.src1466 dd1466 [] := by decide +kernel
theorem smallD1466 : Tall.Small dd1466 := by
  have a : dd1466.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1466 : Tall.Small yy1466 := by
  have a : yy1466.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1466 : Tall.Proof := (.done [2,4,2,8,8,1,4,8,8,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,8,2,1,1,2,2,1,2,1,8,8,8,8,4,4,8,8,8,2,1,1,1,1,1,1,1,1,1,8,1,2,2,1,4,1,16,1,1,1,8,1,5,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,3,2,1,1,1,1,1,8,1,3,16,1,1,1,1,1,1,1,1,1,1,1,2,1,2,8,1,2,1,1,1,1,4,4,8,2,8,8,8,8,2,1,1,1,1,1,8,1,1,1,1,3,1,1,1,1,1,1,2,1,2,1,1,1,2,1,8,8,2,8,1,1,3,1,1,1,1,1,1,1,8,2,1,1,2,8,4,4,8,8,2,1,1,1,16,1,1,1,16,1,2,2,1,1,1,1,2,1,1,1,16,4,1,16,1,2,1,1,1,16,1,16,16,1,1,1,2,4,4,2,2,6,4,16,2,16,4,2,4,4,1,2,16,2,2,1,1,1,1,2,8,2,2,2,1,2,16,4,1,16,2,2,16,2,2,16,2,2,4,2,4,16,1,4,8,1,1,2,2,2,1,1,16,16,16,1,16,2,4,4,2,2,2,1,2,4,2,2,2,2,4,16,1,2,4,16,16,2,16,16,4])
theorem col1466 : Tall.check dd1466 (yy1466.take 299) 5 plan1466 := by decide +kernel
theorem blockx1466w0 : Blocked dd1466 yy1466 5 299 := terminal smallY1466 (by decide +kernel) (Tall.checkSound smallD1466 _ col1466)
theorem thin1466 : Thin dd1466 yy1466 5 := finalRows smallY1466 blockx1466w0
theorem limit1466 : Span.Limit 12 5 Fast.src1466 := Span.submitDirect iso1466 Quick.cover1466 thin1466
#print axioms limit1466
def dd1467 : Bucket := Quick.dd1467
def yy1467 : Bucket := Quick.yy1467
theorem iso1467 : Span.HOK 12 Fast.src1467 dd1467 [] := by decide +kernel
theorem smallD1467 : Tall.Small dd1467 := by
  have a : dd1467.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1467 : Tall.Small yy1467 := by
  have a : yy1467.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1467 : Tall.Proof := (.done [4,4,4,4,4,4,4,4,4,4,20,4,4,4,4,4,4,4,4,4,4,4,16,16,4,20,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,8,2,4,4,4,4,4,2,4,2,10,2,2,2,8,2,10,2,2,2,2,16,2,16,2,10,2,2,8,2,16,2,16,2,4,12,4,4,8,1,1,4,2,2,8,4,4,8,16,1,2,16,8,8,16,2,2,8,1,1,1,2,1,4,4,2,16,2,2,2,2,1,1,8,2,8,8,1,1,2,2,2,1,17,1,1,16,1,1,16,1,1,4,4,4,4,2,1,2,8,2,2,4,2,16,8,1,4,4,4,16,8,2,8,2,4,4,4,4,4,4,2,6,2,2,2,4,2,8,2,2,2,4,2,2,2,8,2,2,4,4,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,8,2,1,4,4,8,8,4,4,8,8,8,4,4,4,4,4,16,4,8,8,8,8,8,8,2,8,8,8,8,2,8,2,8,2,8,8,2,8,1,1,8,8,2,1,2,1,2,1,1,1,2,8,1,8,4,4,2,8,2,2,8,2,2,2,4,4,4,4,2,2,4,4,4,4,4,4,4,4,4,4,4,8,8,8,2,1,2,8,4,8,8,16,4,1,8,1,2,2,1,4,2,2,2,2,2,2,2,1,1,8,8,4,1,4,8,8,2,16,8,8,8])
theorem col1467 : Tall.check dd1467 (yy1467.take 328) 5 plan1467 := by decide +kernel
theorem blockx1467w0 : Blocked dd1467 yy1467 5 328 := terminal smallY1467 (by decide +kernel) (Tall.checkSound smallD1467 _ col1467)
theorem thin1467 : Thin dd1467 yy1467 5 := finalRows smallY1467 blockx1467w0
theorem limit1467 : Span.Limit 12 5 Fast.src1467 := Span.submitDirect iso1467 Quick.cover1467 thin1467
#print axioms limit1467
def dd1468 : Bucket := Quick.dd1468
def yy1468 : Bucket := Quick.yy1468
theorem iso1468 : Span.HOK 12 Fast.src1468 dd1468 [] := by decide +kernel
theorem smallD1468 : Tall.Small dd1468 := by
  have a : dd1468.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1468 : Tall.Small yy1468 := by
  have a : yy1468.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1468 : Tall.Proof := (.done [2,2,1,3,1,1,1,1,2,1,3,1,1,1,1,1,2,1,3,1,1,1,1,1,2,1,2,1,1,1,4,1,1,1,1,8,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,2,1,1,2,16,16,4,4,16,16,16,4,16,1,8,8,4,4,8,4,4,4,2,1,8,1,2,4,1,1,4,2,8,16,8,2,1,2,3,1,2,2,1,1,1,2,2,2,2,1,1,2,1,1,1,1,1,1,2,8,16,1,2,1,1,8,8,8,8,2,1,1,4,8,8,8,2,2,2,2,2,2,4,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,8,1,1,2,2,1,1,2,2,2,2,8,2,1,2,1,1,8,1,1,1,1,1,1,8,2,2,1,1,8,2,1,1,1,2,2,1,2,8,16,8,8,8,16,8,2,4,16,8,8,8,1,1,1,1,4,1,1,1,1,1,2,2,2,1,2,1,1,2,4,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,4,1,1,1,8,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,4,4,8,4,8,4,4,4,16,4,4,16,4,4,16,4,4,4,1,1,8,16,8,2,1,1,1,1,1,16,1,16,1,1,1,1,2,1,1,1,4,2,1,2,1,1,16,16,1])
theorem col1468 : Tall.check dd1468 (yy1468.take 333) 5 plan1468 := by decide +kernel
theorem blockx1468w0 : Blocked dd1468 yy1468 5 333 := terminal smallY1468 (by decide +kernel) (Tall.checkSound smallD1468 _ col1468)
theorem thin1468 : Thin dd1468 yy1468 5 := finalRows smallY1468 blockx1468w0
theorem limit1468 : Span.Limit 12 5 Fast.src1468 := Span.submitDirect iso1468 Quick.cover1468 thin1468
#print axioms limit1468
def dd1469 : Bucket := Quick.dd1469
def yy1469 : Bucket := Quick.yy1469
theorem iso1469 : Span.HOK 12 Fast.src1469 dd1469 [] := by decide +kernel
theorem smallD1469 : Tall.Small dd1469 := by
  have a : dd1469.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1469 : Tall.Small yy1469 := by
  have a : yy1469.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1469 : Tall.Proof := (.done [2,10,8,8,8,8,2,6,2,2,8,2,1,5,1,1,1,1,4,2,2,1,8,4,2,4,1,2,2,2,3,1,8,2,8,2,2,6,2,2,2,8,2,2,4,4,2,2,8,2,1,4,8,8,1,1,1,8,4,4,8,1,8,1,4,4,2,2,4,1,4,4,4,4,1,4,1,1,3,2,16,2,2,2,1,2,4,1,4,4,4,4,1,1,2,2,4,1,2,2,8,2,2,2,2,2,2,2,16,16,8,2,4,2,2,4,4,4,4,4,4,4,2,2,4,2,2,2,2,2,2,2,2,4,2,6,4,2,10,2,2,4,12,4,4,8,8,8,8,4,2,4,2,2,4,2,2,4,4,1,2,4,2,2,2,2,2,2,2,4,4,4,1,1,2,4,4,8,4,1,4,4,4,4,4,2,10,8,2,16,8,16,2,2,4,2,4,8,2,2,4,8,4,8,8,8,2,2,4,2,2,2,2,2,4,16,4,4,4,4,4,2,2,2,6,2,2,4,2,16,2,2,16,4,2,4,8,4,2,2,2,2,1,4,4,4,4,1,2,2,2,4,2,4,2,2,2,4,2,2,2,16,2,2,8,2,2,2,2,2,6,2,2,2,8,2,2,2,1,4,2,2,8,8,2,2,8,8,8,8,1,2,1,2,4,4,2,2,2,8,4,16,4,2,2,2,2,2,4,4,4,2,2,2,16,2,2,2,16,2,8,2,2,2,2,2,2,4,2,2,2,4,2,8,8,8,2,2,2,2,2,2,2,2,2,16,4,1,1,2,4,1,1,8,1,1,8,1,8,1,1,1,1,1,1,1,2,1,1,16,1,16,16,16,16,1,2,1,8,1,2,2,8,16,8,1,1,8,16,8,1,1])
theorem col1469 : Tall.check dd1469 (yy1469.take 392) 5 plan1469 := by decide +kernel
theorem blockx1469w0 : Blocked dd1469 yy1469 5 392 := terminal smallY1469 (by decide +kernel) (Tall.checkSound smallD1469 _ col1469)
theorem thin1469 : Thin dd1469 yy1469 5 := finalRows smallY1469 blockx1469w0
theorem limit1469 : Span.Limit 12 5 Fast.src1469 := Span.submitDirect iso1469 Quick.cover1469 thin1469
#print axioms limit1469
def dd1470 : Bucket := Quick.dd1470
def yy1470 : Bucket := Quick.yy1470
theorem iso1470 : Span.HOK 12 Fast.src1470 dd1470 [] := by decide +kernel
theorem smallD1470 : Tall.Small dd1470 := by
  have a : dd1470.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1470 : Tall.Small yy1470 := by
  have a : yy1470.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1470 : Tall.Proof := (.done [2,8,2,2,8,2,1,1,1,2,2,2,2,2,2,4,6,2,4,12,4,4,4,12,4,4,4,4,8,4,2,8,2,2,8,8,2,4,2,2,4,4,2,8,4,2,8,4,2,8,2,2,2,2,2,8,4,1,2,1,3,2,1,2,2,1,2,2,1,1,8,2,2,2,2,2,2,2,2,2,2,2,4,4,1,1,4,2,2,4,4,2,4,2,1,9,8,1,8,1,1,8,2,1,16,8,4,1,1,1,8,8,8,2,4,4,2,4,2,4,4,4,4,4,12,4,4,4,4,2,4,4,16,4,2,16,1,1,4,8,1,2,2,4,4,2,2,4,2,6,4,2,4,2,4,2,4,4,2,2,2,2,4,4,4,4,4,20,4,4,4,16,4,4,4,8,4,4,4,1,1,1,2,2,1,1,2,16,1,4,8,4,4,2,2,4,16,2,2,2,8,1,8,8,16,4,2,2,2,4,20,4,4,4,16,4,16,4,2,16,8,4,1,8,4,2,2,2,16,2,16,16,4,1,8,8,1,4,4,4,2,2,16,4,2,4,2,2,2,4,4,1,8,1,2,8,8,8,8,2,2,1,1,2,4,8,2,4,2,4,2,2,2,4,2,16,16,16,8,2,8,2,2,8,8,8,8,4,2,2,2,1,16,4,4,16,4,4,4,4,4,2,4,4,4,2,8,4,4,8,8,2,8,8,8,4,8,16,2,1,2,4,4,4,2,2,4,4,16,1,4,1,2,16,4,4,4,4,1,4,4,4,4,4,4,16,4,16,4,4,4,4,4,4,16,4,8,1,8,16,16,4,1])
theorem col1470 : Tall.check dd1470 (yy1470.take 363) 5 plan1470 := by decide +kernel
theorem blockx1470w0 : Blocked dd1470 yy1470 5 363 := terminal smallY1470 (by decide +kernel) (Tall.checkSound smallD1470 _ col1470)
theorem thin1470 : Thin dd1470 yy1470 5 := finalRows smallY1470 blockx1470w0
theorem limit1470 : Span.Limit 12 5 Fast.src1470 := Span.submitDirect iso1470 Quick.cover1470 thin1470
#print axioms limit1470
def dd1471 : Bucket := Quick.dd1471
def yy1471 : Bucket := Quick.yy1471
theorem iso1471 : Span.HOK 12 Fast.src1471 dd1471 [] := by decide +kernel
theorem smallD1471 : Tall.Small dd1471 := by
  have a : dd1471.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1471 : Tall.Small yy1471 := by
  have a : yy1471.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1471 : Tall.Proof := (.done [1,3,1,1,2,1,1,3,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,3,1,1,2,2,1,1,3,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,2,1,2,4,8,2,1,2,2,2,1,1,2,4,1,1,2,1,16,1,4,16,4,4,2,8,1,2,1,1,2,1,1,2,1,1,2,1,1,1,3,1,2,10,2,2,2,10,2,2,2,1,2,16,1,2,2,1,2,2,1,2,2,1,8,8,2,2,8,4,8,8,2,1,8,9,1,8,8,8,8,1,1,1,2,8,2,8,2,2,2,2,1,2,8,4,8,1,1,1,1,2,2,4,1,4,1,16,2,16,2,1,2,2,2,1,2,2,1,1,8,8,1,2,2,1,1,1,1,1,1,16,16,16,16,4,4,4,1,1,1,1,2,2,8,4,8,1,1,1,3,1,2,1,2,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,16,1,1,1,1,1,1,8,2,1,1,1,4,2,2,8,4,1,2,1,2,2,2,8,1,1,1,16,1,8,2,2,10,2,8,2,2,8,2,2,2,2,2,8,2,2,16,1,1,1,1,2,2,1,2,8,8,8,8,2,1,4,1,1,1,1,8,2,4,8,4,8,8])
theorem col1471 : Tall.check dd1471 (yy1471.take 356) 5 plan1471 := by decide +kernel
theorem blockx1471w0 : Blocked dd1471 yy1471 5 356 := terminal smallY1471 (by decide +kernel) (Tall.checkSound smallD1471 _ col1471)
theorem thin1471 : Thin dd1471 yy1471 5 := finalRows smallY1471 blockx1471w0
theorem limit1471 : Span.Limit 12 5 Fast.src1471 := Span.submitDirect iso1471 Quick.cover1471 thin1471
#print axioms limit1471
def dd1472 : Bucket := Quick.dd1472
def yy1472 : Bucket := Quick.yy1472
theorem iso1472 : Span.HOK 12 Fast.src1472 dd1472 [] := by decide +kernel
theorem smallD1472 : Tall.Small dd1472 := by
  have a : dd1472.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1472 : Tall.Small yy1472 := by
  have a : yy1472.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1472 : Tall.Proof := (.done [4,8,8,16,4,4,4,4,4,2,4,4,8,4,4,4,4,16,1,2,4,2,1,1,2,2,2,1,4,16,2,2,2,2,1,1,2,4,4,4,2,2,2,4,4,12,4,8,12,4,4,4,6,2,4,8,4,8,4,4,8,2,4,4,4,2,8,4,4,4,4,4,8,2,2,8,2,4,8,2,2,4,2,2,2,2,4,4,4,8,4,4,4,4,4,2,2,4,4,2,4,2,4,2,16,16,4,2,2,2,8,4,8,4,8,4,8,2,16,4,16,2,16,2,16,2,4,4,4,4,2,4,2,4,2,4,8,2,4,16,16,8,4,4,2,8,2,4,2,16,2,1,2,2,2,2,2,16,1,16,2,8,2,16,2,16,1,1,4,1,1,2,8,8,16,4,16,2,1,3,1,1,8,2,8,1,1,1,1,2,1,8,1,1,1,1,2,1,1,1,1,2,1,1,1,1,2,2,16,2,2,8,8,2,2,8,2,2,16,4,4,8,2,2,2,2,2,2,2,1,1,16,2,2,16,2,16,2,2,8,16,2,4,4,4,16,4,4,4,4,4,4,2,1,1,4,4,4,4,2,16,16,2,2,2,1,8,16,1,16,16,1,1,1,1,2,2])
theorem col1472 : Tall.check dd1472 (yy1472.take 277) 5 plan1472 := by decide +kernel
theorem blockx1472w0 : Blocked dd1472 yy1472 5 277 := terminal smallY1472 (by decide +kernel) (Tall.checkSound smallD1472 _ col1472)
theorem thin1472 : Thin dd1472 yy1472 5 := finalRows smallY1472 blockx1472w0
theorem limit1472 : Span.Limit 12 5 Fast.src1472 := Span.submitDirect iso1472 Quick.cover1472 thin1472
#print axioms limit1472
def dd1473 : Bucket := Quick.dd1473
def yy1473 : Bucket := Quick.yy1473
theorem iso1473 : Span.HOK 12 Fast.src1473 dd1473 [] := by decide +kernel
theorem smallD1473 : Tall.Small dd1473 := by
  have a : dd1473.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1473 : Tall.Small yy1473 := by
  have a : yy1473.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1473 : Tall.Proof := (.done [4,4,1,1,8,1,1,1,1,8,4,8,4,4,4,1,2,6,2,4,2,2,4,2,2,2,4,2,2,4,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,1,3,2,1,2,8,2,1,2,2,2,1,1,2,2,8,2,2,2,2,2,4,4,4,4,4,4,4,2,2,6,4,2,4,2,2,4,12,4,4,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,2,2,4,4,16,2,2,4,4,4,8,8,2,4,2,2,2,2,8,4,2,4,2,4,4,8,8,8,4,4,16,16,8,8,8,8,2,4,1,4,8,4,2,8,2,8,4,8,1,1,4,4,8,8,1,1,4,1,1,4,4,4,4,1,4,4,2,2,4,2,2,2,2,2,2,2,2,1,8,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,1,1,2,2,8,2,4,4,2,2,8,2,4,4,4,4,4,8,16,16,16,4,2,4,16,16,16,16,8,8,16,4,1,4,1,4,4,2,2,16,4,4,4,4,2,16,16,16,8,8,8,1,4,1,8,4,4,1,16,2])
theorem col1473 : Tall.check dd1473 (yy1473.take 256) 5 plan1473 := by decide +kernel
theorem blockx1473w0 : Blocked dd1473 yy1473 5 256 := terminal smallY1473 (by decide +kernel) (Tall.checkSound smallD1473 _ col1473)
theorem thin1473 : Thin dd1473 yy1473 5 := finalRows smallY1473 blockx1473w0
theorem limit1473 : Span.Limit 12 5 Fast.src1473 := Span.submitDirect iso1473 Quick.cover1473 thin1473
#print axioms limit1473
def dd1474 : Bucket := Quick.dd1474
def yy1474 : Bucket := Quick.yy1474
theorem iso1474 : Span.HOK 12 Fast.src1474 dd1474 [] := by decide +kernel
theorem smallD1474 : Tall.Small dd1474 := by
  have a : dd1474.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1474 : Tall.Small yy1474 := by
  have a : yy1474.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1474 : Tall.Proof := (.done [1,8,8,2,8,8,8,8,8,8,2,8,8,2,8,1,4,1,2,1,2,1,3,1,1,2,1,1,1,1,1,1,1,1,1,3,8,1,2,1,1,3,8,1,1,8,1,1,1,1,1,1,1,1,1,8,8,1,1,2,10,8,2,2,8,8,8,8,2,8,2,2,1,3,1,2,2,1,1,1,2,1,1,1,3,1,1,4,16,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,2,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,2,1,1,8,1,1,8,1,8,1,8,1,1,1,8,1,1,4,1,17,16,1,8,10,8,2,16,8,9,8,1,1,8,1,2,1,1,2,1,1,2,1,1,16,1,1,2,1,16,8,1,1,2,1,1,8,1,2,1,1,1,2,2,2,8,8,8,4,1,2,1,4,2,1,2,1,2,8,4,2,2,2,2,1,2,2,2,2,4,4,16,1,4,1,1,16,2,16,2,2,2,2,2,8,8,8,8,2,2,8,2,8,2,2,2,1,4,4,1,4,1,1,1,1,1,1,1,3,2,1,1,2,1,1,1,1,1,8,2,8,1,1,1,1,1,8,8,4,8,8,8,4,2,8,8,8,1,3,4,1,4,2,1,1,1,2,1,1,8,1,1,1,1,1,1,1,1,2,2,4,4,1,8,1,1,1,1,1,1,2,8,2,8,8,1,1,8,8,1,1,8,4,2,1,2,4,1,1,4,4])
theorem col1474 : Tall.check dd1474 (yy1474.take 357) 5 plan1474 := by decide +kernel
theorem blockx1474w0 : Blocked dd1474 yy1474 5 357 := terminal smallY1474 (by decide +kernel) (Tall.checkSound smallD1474 _ col1474)
theorem thin1474 : Thin dd1474 yy1474 5 := finalRows smallY1474 blockx1474w0
theorem limit1474 : Span.Limit 12 5 Fast.src1474 := Span.submitDirect iso1474 Quick.cover1474 thin1474
#print axioms limit1474
end Ribbon
