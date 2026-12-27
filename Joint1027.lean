import Simples
import FamilyLists
import ScreenGroup128
import ScreenGroup129
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1027 : Bucket := Quick.dd1027
def yy1027 : Bucket := Quick.yy1027
theorem iso1027 : Span.HOK 12 Fast.src1027 dd1027 [] := by decide +kernel
theorem smallD1027 : Tall.Small dd1027 := by
  have a : dd1027.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1027 : Tall.Small yy1027 := by
  have a : yy1027.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1027 : Tall.Proof := (.done [1,1,1,1,1,1,2,2,2,2,2,2,2,18,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,16,2,2,2,2,2,2,2,2,1,4,4,3,1,3,8,1,1,1,1,1,17,16,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,3,1,8,1,4,8,1,1,4,2,8,1,2,4,2,4,4,2,2,2,18,2,2,2,2,2,16,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,2,4,2,4,2,4,4,2,2,2,1,1,1,4,2,4,2,2,2,6,2,2,2,2,2,2,2,2,2,2,4,1,2,2,2,18,2,2,2,2,2,2,2,2,2,2,1,2,2,2,4,2,4,1,4,3,1,1,1,1,2,2,1,2,1,1,1,2,1,1,2,2,1,1,1,2,2,2,2,2,1,1,8,8,8,8,8,2,8,8,16,1,1,1,4,4,4,8,8,4,4,8,1,1,1,1,2,1,1,1,1,1,1,1,1,8,16,8,24,16,8,16,8,8,8,8,8,8,16,4,4,2,8,4,4,4,2,4,8,1,1,1,16,2,2,16,8,16,1,1,4,1,1,1,2,16,16,16,2,2,18,2,2,2,16,16,2,2,2,16,2,16,4,1,1,1,1,2,1,4,16,4,1,2,2,1,8,8,8,8,16,16,8])
theorem col1027 : Tall.check dd1027 (yy1027.take 361) 5 plan1027 := by decide +kernel
theorem blockx1027w0 : Blocked dd1027 yy1027 5 361 := terminal smallY1027 (by decide +kernel) (Tall.checkSound smallD1027 _ col1027)
theorem thin1027 : Thin dd1027 yy1027 5 := finalRows smallY1027 blockx1027w0
theorem limit1027 : Span.Limit 12 5 Fast.src1027 := Span.submitDirect iso1027 Quick.cover1027 thin1027
#print axioms limit1027
def dd1028 : Bucket := Quick.dd1028
def yy1028 : Bucket := Quick.yy1028
theorem iso1028 : Span.HOK 12 Fast.src1028 dd1028 [] := by decide +kernel
theorem smallD1028 : Tall.Small dd1028 := by
  have a : dd1028.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1028 : Tall.Small yy1028 := by
  have a : yy1028.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1028 : Tall.Proof := (.done [4,8,8,1,8,1,8,8,8,4,1,1,1,2,1,1,1,1,1,1,1,1,1,4,1,4,1,1,1,1,2,1,1,1,2,1,2,1,2,2,1,1,1,4,8,8,16,8,8,16,4,16,4,1,1,1,2,2,2,2,2,16,2,2,4,4,1,2,1,3,1,2,8,1,2,2,2,1,2,1,1,2,1,8,8,8,1,1,2,2,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,2,1,1,2,2,2,2,8,4,1,1,8,8,8,8,8,16,3,2,2,16,1,2,1,1,1,4,1,1,16,2,2,4,4,2,4,2,2,1,1,1,1,2,2,2,1,1,1,1,1,2,2,1,16,2,1,1,1,1,1,8,2,2,2,2,8,8,8,2,16,2,1,4,16,2,2,1,2,2,2,8,8,16,1,2,1,2,8,1,1,8,8,8,1,1,1,1,1,1,16,1,1,1,2,1,8,8,1,8,1,16,16,2,2,1,1,1,1,4,2,4,8,4,8,1,1,4,1,2,8,16,8,8,8,1,2,4,4,1])
theorem col1028 : Tall.check dd1028 (yy1028.take 252) 5 plan1028 := by decide +kernel
theorem blockx1028w0 : Blocked dd1028 yy1028 5 252 := terminal smallY1028 (by decide +kernel) (Tall.checkSound smallD1028 _ col1028)
theorem thin1028 : Thin dd1028 yy1028 5 := finalRows smallY1028 blockx1028w0
theorem limit1028 : Span.Limit 12 5 Fast.src1028 := Span.submitDirect iso1028 Quick.cover1028 thin1028
#print axioms limit1028
def dd1029 : Bucket := Quick.dd1029
def yy1029 : Bucket := Quick.yy1029
theorem iso1029 : Span.HOK 12 Fast.src1029 dd1029 [] := by decide +kernel
theorem smallD1029 : Tall.Small dd1029 := by
  have a : dd1029.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1029 : Tall.Small yy1029 := by
  have a : yy1029.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1029 : Tall.Proof := (.done [1,1,1,4,4,4,4,4,4,4,4,4,2,2,2,1,2,1,1,1,4,2,2,1,1,1,4,4,4,1,4,1,4,2,1,1,4,4,4,1,4,2,1,8,8,8,4,1,8,1,1,1,8,1,1,1,2,3,1,1,4,2,8,1,1,1,4,5,4,12,4,4,5,4,4,4,4,4,4,4,4,8,4,4,4,2,2,4,1,1,4,4,4,4,1,4,5,1,4,4,1,1,4,4,4,4,1,2,2,2,2,8,4,1,4,1,2,8,1,4,2,1,1,1,8,1,1,1,4,12,4,4,4,4,4,4,4,4,4,4,4,1,4,4,1,4,1,1,1,1,1,1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,2,2,2,2,2,2,2,8,10,2,8,2,2,2,2,2,8,8,2,2,1,1,1,1,8,2,1,4,5,1,4,4,1,4,4,4,4,4,4,1,1,4,1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,4,1,4,1,2,4,4,4,4,4,8,4,4,8,1,1,8,2,8,2,2,4,4,4,4,4,4,4,8,8,4,1,2,2,1,1,1,2,8,8,2,2,1,3,2,2,1,1,1,1,3,2,1,1,1,1,1,1,1,8,1,2,1,1,1,1,1,1,1,1,1,4,1,1,1,1,2,2,2,8,4,2,1,1,4,4,2,2,4,4,4,4,4,2,1,1,8,8,4,1,1,1,1,1])
theorem col1029 : Tall.check dd1029 (yy1029.take 340) 5 plan1029 := by decide +kernel
theorem blockx1029w0 : Blocked dd1029 yy1029 5 340 := terminal smallY1029 (by decide +kernel) (Tall.checkSound smallD1029 _ col1029)
theorem thin1029 : Thin dd1029 yy1029 5 := finalRows smallY1029 blockx1029w0
theorem limit1029 : Span.Limit 12 5 Fast.src1029 := Span.submitDirect iso1029 Quick.cover1029 thin1029
#print axioms limit1029
def dd1030 : Bucket := Quick.dd1030
def yy1030 : Bucket := Quick.yy1030
theorem iso1030 : Span.HOK 12 Fast.src1030 dd1030 [] := by decide +kernel
theorem smallD1030 : Tall.Small dd1030 := by
  have a : dd1030.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1030 : Tall.Small yy1030 := by
  have a : yy1030.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1030 : Tall.Proof := (.done [4,2,2,2,4,4,2,4,4,4,4,4,2,4,2,4,8,4,4,4,4,4,4,4,1,4,4,1,1,1,1,4,8,1,1,1,1,1,1,1,1,2,4,4,8,2,4,2,8,8,8,2,8,8,2,2,2,2,8,2,1,3,1,2,8,1,2,2,2,2,8,2,2,2,8,1,2,1,2,1,2,2,2,1,1,3,1,1,8,2,1,1,8,1,2,1,1,1,2,1,2,1,2,4,1,4,2,1,1,1,8,2,2,8,2,2,2,2,8,8,2,2,2,2,8,2,2,8,2,1,1,1,1,8,1,8,1,1,1,1,1,1,4,2,2,2,2,2,8,1,4,2,1,8,1,1,1,1,1,1,1,1,1,1,4,2,1,1,2,1,2,2])
theorem col1030 : Tall.check dd1030 (yy1030.take 172) 5 plan1030 := by decide +kernel
theorem blockx1030w0 : Blocked dd1030 yy1030 5 172 := terminal smallY1030 (by decide +kernel) (Tall.checkSound smallD1030 _ col1030)
theorem thin1030 : Thin dd1030 yy1030 5 := finalRows smallY1030 blockx1030w0
theorem limit1030 : Span.Limit 12 5 Fast.src1030 := Span.submitDirect iso1030 Quick.cover1030 thin1030
#print axioms limit1030
def dd1031 : Bucket := Quick.dd1031
def yy1031 : Bucket := Quick.yy1031
theorem iso1031 : Span.HOK 12 Fast.src1031 dd1031 [] := by decide +kernel
theorem smallD1031 : Tall.Small dd1031 := by
  have a : dd1031.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1031 : Tall.Small yy1031 := by
  have a : yy1031.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1031 : Tall.Proof := (.done [2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,8,8,8,8,3,1,1,1,2,2,1,2,1,2,1,2,2,1,1,1,2,1,1,1,1,1,1,2,2,1,4,8,8,8,8,8,8,1,8,1,1,1,1,4,4,1,8,1,1,1,1,1,4,1,1,1,8,1,4,4,8,16,8,8,16,2,4,4,4,4,2,4,2,16,8,16,8,2,4,2,2,1,4,4,4,4,1,8,1,8,8,8,8,8,8,8,8,8,8,8,8,1,8,4,16,16,16,2,8,16,16,16,2,16,8,16,8,8,8,16,8,8,8,16,16,2,2,1,8,4,4,2,16,16,8,8,1,1,1,2,2,1,16,2,1,1,4,1,1,1,2,4,8,1,1,16,1,1,1,16,1,8,1,16,4,8])
theorem col1031 : Tall.check dd1031 (yy1031.take 185) 5 plan1031 := by decide +kernel
theorem blockx1031w0 : Blocked dd1031 yy1031 5 185 := terminal smallY1031 (by decide +kernel) (Tall.checkSound smallD1031 _ col1031)
theorem thin1031 : Thin dd1031 yy1031 5 := finalRows smallY1031 blockx1031w0
theorem limit1031 : Span.Limit 12 5 Fast.src1031 := Span.submitDirect iso1031 Quick.cover1031 thin1031
#print axioms limit1031
def dd1032 : Bucket := Quick.dd1032
def yy1032 : Bucket := Quick.yy1032
theorem iso1032 : Span.HOK 12 Fast.src1032 dd1032 [] := by decide +kernel
theorem smallD1032 : Tall.Small dd1032 := by
  have a : dd1032.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1032 : Tall.Small yy1032 := by
  have a : yy1032.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1032 : Tall.Proof := (.done [2,2,10,2,1,2,8,2,1,2,2,2,2,2,2,1,2,1,1,1,2,1,1,1,3,1,1,16,1,1,1,1,1,8,8,1,2,8,1,1,2,2,1,2,1,1,2,2,1,2,2,2,2,2,2,1,2,2,1,1,8,2,2,6,4,2,2,2,16,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,2,2,1,2,1,1,2,2,2,2,8,8,8,8,8,1,1,2,1,1,1,1,1,2,2,2,2,1,16,2,2,2,1,1,1,2,1,4,4,1,1,8,4,2,8,1,1,9,1,1,1,1,1,1,1,1,1,4,4,4,8,4,1,9,1,1,8,1,1,1,8,1,1,1,1,8,1,1,1,2,6,2,4,2,2,4,2,2,2,4,4,12,4,4,4,4,4,4,4,8,4,2,4,4,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,4,4,2,2,4,4,4,2,4,2,2,4,2,2,1,8,4,1,2,4,4,4,1,4,4,1,1,1,8,1,8,1,1,4,4,8,16,4,8,8,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,1,2,6,2,4,4,2,2,4,4,2,4,4,1,4,4,4,4,4,1,8,1,2,8,8,8,8,8,8,1,1,8,8,1,2,16,9,8,1,16,8,8,16,8,8,1,16,8,16,16,1,1,1,8,2,8,1,16,16,1,1,1,8,8,1,9,1,1,8,1,1,1,8,1,1,1,1,8,1,2,1,16,8,1,8,1,1,1,2,2,1,1,1,8,16,8,16,1,1,8,8,8,8,16,1,1,8,8,1,1,8,8,8,8,8,1,8,1,8])
theorem col1032 : Tall.check dd1032 (yy1032.take 395) 5 plan1032 := by decide +kernel
theorem blockx1032w0 : Blocked dd1032 yy1032 5 395 := terminal smallY1032 (by decide +kernel) (Tall.checkSound smallD1032 _ col1032)
theorem thin1032 : Thin dd1032 yy1032 5 := finalRows smallY1032 blockx1032w0
theorem limit1032 : Span.Limit 12 5 Fast.src1032 := Span.submitDirect iso1032 Quick.cover1032 thin1032
#print axioms limit1032
def dd1033 : Bucket := Quick.dd1033
def yy1033 : Bucket := Quick.yy1033
theorem iso1033 : Span.HOK 12 Fast.src1033 dd1033 [] := by decide +kernel
theorem smallD1033 : Tall.Small dd1033 := by
  have a : dd1033.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1033 : Tall.Small yy1033 := by
  have a : yy1033.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1033 : Tall.Proof := (.done [8,4,4,4,4,4,4,4,4,2,4,4,4,4,4,1,1,4,4,4,4,2,2,6,4,2,4,2,4,4,2,2,1,4,4,1,1,1,1,1,1,2,1,1,1,1,1,4,1,1,1,8,1,1,1,8,8,8,8,1,1,1,4,1,1,1,4,2,8,1,1,8,8,8,1,8,1,4,1,2,2,2,4,2,1,2,4,4,8,8,2,1,2,16,4,8,8,8,1,1,3,8,8,1,1,1,1,8,8,8,1,8,8,8,8,8,8,2,1,1,8,1,2,2,2,8,2,4,4,1,1,2,1,1,1,2,4,4,4,4,2,4,6,4,2,2,4,2,2,1,2,1,1,4,1,4,2,2,2,4,4,2,4,8,8,1,4,1,1,1,1,1,1,1,1,1,4,1,1,1,1,2,1,2,2,8,16,2,1,2,2,2,2,1,2,1,8,2,2,1,16,8,8])
theorem col1033 : Tall.check dd1033 (yy1033.take 203) 5 plan1033 := by decide +kernel
theorem blockx1033w0 : Blocked dd1033 yy1033 5 203 := terminal smallY1033 (by decide +kernel) (Tall.checkSound smallD1033 _ col1033)
theorem thin1033 : Thin dd1033 yy1033 5 := finalRows smallY1033 blockx1033w0
theorem limit1033 : Span.Limit 12 5 Fast.src1033 := Span.submitDirect iso1033 Quick.cover1033 thin1033
#print axioms limit1033
def dd1034 : Bucket := Quick.dd1034
def yy1034 : Bucket := Quick.yy1034
theorem iso1034 : Span.HOK 12 Fast.src1034 dd1034 [] := by decide +kernel
theorem smallD1034 : Tall.Small dd1034 := by
  have a : dd1034.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1034 : Tall.Small yy1034 := by
  have a : yy1034.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1034 : Tall.Proof := (.done [1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,2,1,2,2,2,4,2,1,1,16,2,2,2,2,1,3,1,2,2,2,2,2,1,2,2,16,2,8,1,1,2,2,4,16,4,4,2,1,8,1,1,2,2,2,1,2,4,4,4,1,4,4,4,4,8,4,8,8,1,8,2,4,4,4,16,1,1,8,8,8,1,8,2,16,8,8,8,4,4,8,16,8,2,2,2,2,2,2,2,2,8,8,8,2,2,2,2,2,2,6,2,4,2,2,2,4,8,16,2,2,2,4,4,4,2,2,8,2,4,4,4,4,8,4,2,8,2,2,2,2,2,4,4,4,8,8,2,2,4,4,2,8,4,2,2,2,1,8,4,4,8,4,4,16,16,8,8,8,8,8])
theorem col1034 : Tall.check dd1034 (yy1034.take 175) 5 plan1034 := by decide +kernel
theorem blockx1034w0 : Blocked dd1034 yy1034 5 175 := terminal smallY1034 (by decide +kernel) (Tall.checkSound smallD1034 _ col1034)
theorem thin1034 : Thin dd1034 yy1034 5 := finalRows smallY1034 blockx1034w0
theorem limit1034 : Span.Limit 12 5 Fast.src1034 := Span.submitDirect iso1034 Quick.cover1034 thin1034
#print axioms limit1034
def dd1035 : Bucket := Quick.dd1035
def yy1035 : Bucket := Quick.yy1035
theorem iso1035 : Span.HOK 12 Fast.src1035 dd1035 [] := by decide +kernel
theorem smallD1035 : Tall.Small dd1035 := by
  have a : dd1035.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1035 : Tall.Small yy1035 := by
  have a : yy1035.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1035 : Tall.Proof := (.done [2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,4,1,1,2,1,1,1,1,1,2,2,2,2,2,4,2,2,2,2,2,3,2,2,2,2,2,2,2,1,1,1,2,1,2,2,2,1,4,1,1,4,8,4,2,8,4,4,4,8,2,4,1,2,1,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,2,2,2,1,2,2,1,2,1,2,2,8,4,4,4,8,1,1,4,1,8,4,1,1])
theorem col1035 : Tall.check dd1035 (yy1035.take 120) 5 plan1035 := by decide +kernel
theorem blockx1035w0 : Blocked dd1035 yy1035 5 120 := terminal smallY1035 (by decide +kernel) (Tall.checkSound smallD1035 _ col1035)
theorem thin1035 : Thin dd1035 yy1035 5 := finalRows smallY1035 blockx1035w0
theorem limit1035 : Span.Limit 12 5 Fast.src1035 := Span.submitDirect iso1035 Quick.cover1035 thin1035
#print axioms limit1035
def dd1036 : Bucket := Quick.dd1036
def yy1036 : Bucket := Quick.yy1036
theorem iso1036 : Span.HOK 12 Fast.src1036 dd1036 [] := by decide +kernel
theorem smallD1036 : Tall.Small dd1036 := by
  have a : dd1036.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1036 : Tall.Small yy1036 := by
  have a : yy1036.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1036 : Tall.Proof := (.done [8,8,4,8,8,8,1,8,1,1,2,2,2,6,2,2,2,8,4,4,4,4,1,4,1,4,1,1,1,2,2,2,1,2,2,2,1,4,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,1,4,4,4,4,4,2,2,4,2,4,2,1,2,1,2,1,1,2,8,2,2,1,1,4,8,1,1,4,1,4,4,4,4,4,4,4,4,4,4,1,4,1,4,4,8,8,8,1,4,4,4,4,8,4,4,4,4,4,4,4,1,1,2,2,2,2,4,2,8,4,4,4,4,4,4,1,4,4,2,1,2,2,2,2,1,1,2,2,2,4,4,2,4,2,1,2,1,2,2,2,1,1,1,4,4,2,1,4])
theorem col1036 : Tall.check dd1036 (yy1036.take 165) 5 plan1036 := by decide +kernel
theorem blockx1036w0 : Blocked dd1036 yy1036 5 165 := terminal smallY1036 (by decide +kernel) (Tall.checkSound smallD1036 _ col1036)
theorem thin1036 : Thin dd1036 yy1036 5 := finalRows smallY1036 blockx1036w0
theorem limit1036 : Span.Limit 12 5 Fast.src1036 := Span.submitDirect iso1036 Quick.cover1036 thin1036
#print axioms limit1036
def dd1037 : Bucket := Quick.dd1037
def yy1037 : Bucket := [67660351,71838271,206053951,206055487,71854623,88615471,88877103,88877583,206841911,13412887,88876679,206841479,88908423,88908935,206710843,87033771,85207467,1257131,68365995,67317419,68234923,68300459,68357803,70323883,68363947,202581675,135472811,84092587,151201451,201533099,202450603,85075627,152184491,202516139,202573483,153290411,204539563,17017515,68364971,84093611,85076651,19106475,84124331,202580651,153322155,68365483,202583211,135474347,201534635,202452139,202517675,136547499,137563307,202575019,204541099,84124843,202581163,153322667,17279147,202582187,152447147,153323691,90703659,73966379,88646443,90219307,27837227,90735403,90735915,7121195,23898411,19704107,21801259,23374123,23636267,8137003,20719915,23865643,88877355,90712363,23890219,23896363,88908075,90743083,1781291,2829867,67841579,68365867,6499883,71511595,3747371,6893099,74001963,69807659,71904811,70331947,73477675,72494635,7876139,73936427,74460715,73993771,204494379,3761707,69821995,70346283,84616747,202581547,153298475,205727275,73999915,204547627,152708651,206710315,204555819,3762731,69823019,70347307,2861611,17541675,6531627,19114539,6924843,23243307,3877419,84617771,74000939,19630635,84648491,74031659,27902507,86622763,94487083,2862123,6532139,6925355,3877931,137571371,202583083,205728811,74001451,204549163,138030123,206711851,19637291,84649003,74032171,86615083,90743851,154805291,154417195,19638315,23898155,154806315,71672715,84255627,88384395,80028555,68365963,71511691,72494731,202581643,205727371,206710411,204555915,4696715,17279627,21408395,202583179,205728907,206711947,59335435,61891339,80061195,74031883,94479115,88908555,113582859,27902731,23898379,113615115,3878411,74001931,74016267,74017291,108006707,171459891,44833075,203970099,171449395,206711859,3968419,20743587,154437027,154699171,18655651,20744611,154440099,1781411,67841699,68365987,3870371,84616867,202581667,152708771,154797731,1813155,17541795,18524835,84617891,3902115,19630755,20613795,84648611,154829475,1551523,1813667,2010275,202583203,3902627,137596067,138054819,154440867,84649123,18785443,154829987,18786467,154831011,54027043,90743587,8162595,8169763,20752675,23898403,3878435,74001955,154805795,3910179,19638819,20621859,3910691,8170531,88908675,8162691,18786947,69814845,73992765,74009117,23345261,90712621,23900261,53260389,56930405,68380793,67856953,101927129,169035993,202590425,87033833,68300521,85075689,85076713,68365545,90703721,23634793,90743657,73966441,86549353,88646505,90219369,90710889,90735465,90735977,90743145,7482985,72494697,74460777,20588137,90711657,23243369,90743401,6532201,19637353,84649065,74032233,86615145,90743913,68365993,202581673,202583209,90743593,23898409,3878441,74001961,3892777,154805801,3893801,19638825,108006857,72494793,206710473,202583241,205728969,206712009,101934281,90743625,154805833,113582985,101911793,101934193,90743649,17326974,88613694,88615230,84552254,88222270,88615486,160047710,88877358,155330254,155591374,29909838,59269966,62939982,160048718,96609934,88877366,160048726,88900502,88908566,51929958,18753222,139863750,152446662,155592390,152708806,14036550,88908678,85068282,84550522,27919226,85076346,84583258,96641818,20056042,85067754,87033834,85074922,85076458,68300522,85075690,85076714,68365546,20580202,27920234,28444522,96601962,90703722,19571562,84583274,23241578,88253290,23634794,90743658,73966442,86549354,88646506,90219370,20587370,90710890,90735466,90735978,23243114,90743146,7482986,72494698,74460778,20588138,90711658,23243370,90743402,6532202,19637354,84649066,74032234,86615146,90743914,28444586,68365994,202581674,202583210,90743594,23898410,3878442,74001962,204559914,154805802,19638826,72494794,206710474,202583242,205728970,206712010,90743626,62006090,154805834,84543474,27920242,45223282,61998450,61999474,154830162,20580322,20620130,90743650,154830242,18786722,90743656,3346091,137561771,154273451,3878443,3354155,3812907,7482923,3870251,3876395,137569835,138028587,154281515,154797611,20472619,23634731,90743595,86549291,90710827,19605035,86582827,20588075,154805803,153757227,154674731,90711595,19638827,19507755,19573291,23636523,19606059,86583851,20589099,90712619,86598187,19636779,86614571,90743339,154804779,27878155,54027019,61367051,27894539,86614795,23896843,90743563,154805771,19638795,23898635]
theorem iso1037 : Span.HOK 12 Fast.src1037 dd1037 [] := by decide +kernel
theorem smallD1037 : Tall.Small dd1037 := by
  have a : dd1037.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1037 : Tall.Small yy1037 := by
  have a : yy1037.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1037 : Tall.Proof := (.done [1,1,1,16,1,1,1,1,4,1,1,1,1,1,4,1,2,2,18,2,2,2,2,2,2,10,2,1,2,2,2,1,8,2,2,2,2,1,2,1,1,2,2,2,8,2,10,2,2,2,2,4,16,2,2,2,2,8,2,2,2,4,1,4,1,1,8,1,4,4,12,4,16,4,4,4,4,4,16,4,4,4,16,4,2,2,2,2,2,2,2,1,3,2,1,2,2,2,1,1,2,2,16,2,2,2,1,2,2,2,1,2,1,2,2,2,2,2,2,2,2,2,2,1,2,2,2,8,8,4,8,4,16,2,2,2,2,2,2,2,2,2,8,8,2,2,4,4,4,8,4,2,4,8,4,4,1,4,2,2,2,2,2,2,2,16,1,1,2,2,2,16,1,4,16,8,1,4,16,4,4,2,2,1,4,4,4,4,16,8,4,4,4,4,4,4,4,4,2,2,2,2,1,2,1,1,2,1,1,1,2,8,1,4,1,2,2,4,2,4,4,8,4,4,8,8,4,8,1,1,4,4,4,4,2,4,1,4,4,1,2,4,1,4,1,16,16,16,16,16,8,8,8,2,2,2,2,2,2,2,2,1,2,1,1,5,4,4,1,1,1,1,8,4,2,2,2,8,1,1,1,2,2,2,2,2,1,2,2,2,4,4,2,2,2,8,2,16,2,2,2,2,2,2,2,1,8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,2,1,1,8,2,2,2,2,2,2,1,2,8,8,8,1,1,8,1,1,1,1,5,1,1,1,1,8,1,1,4,4,4,8,1,1,8,1,1,1,8,8,8,4,8,1,2,2,2,2,1,4,8,1,16,8,4,1,2,2,2,2,1,8,8,1,8,8,8,8,8,8,8,1,8,4,1])
theorem col1037 : Tall.check dd1037 (yy1037.take 418) 5 plan1037 := by decide +kernel
theorem blockx1037w2 : Blocked dd1037 yy1037 5 418 := terminal smallY1037 (by decide +kernel) (Tall.checkSound smallD1037 _ col1037)
def pool1037 : ℕ := 0x2d9541612baa0b49d130595a28c2c2d94616529a30b0d4d1858ea18c2c670c6161a9630b49d111595a288aca53445612ba22b294b11595a0a8ac27454565292a2b095951585a2a8ac2555456129aa2b095d51595a098ad2704c5692a262b49d131584e898aca524c5612b262b2b4119594a28cacad14656168a32b09c3195a4e818ad2644c5683a262b419931580ec98ac0761c560722e2b01d171580ccb8ac0765c5693206ab419835580cc3aacad146d011ea9a249d42d115a28d8827546c413a07e249d42a90ec825c87640ae42b20d720d503b914281fc92744c943b2234a2b451a53148b3298865994c132cca62913651148bb28257545493a262a618ab1511a4b8a80765c5416ca92a2b45195304cb2a98264d544132eaa0d903d515a291a8a5348d4469a46a285d23504ae91a80c758d4568a26a0b1553515a099a82744cd44702e6a229173501c8b9a8ad142d4162a96a2b442b515a20da8ad046d413a236a2b051b515228da8a5146d4468a36a2b451b505a28da8a8546d4162a36a28551b504aa8da8ad00ed45c2076a0d903b506a81da82740ed44132cea289157514489ba88245dd451229ea28911f514c01fa8a240fd413207ea2e1518d142a8d68a2452f41aa037a28511bd144827e8a99470c0d62e4648d136325189b1922c4d8c85626c608f13630c618d98a99462c54c83964c5132b1530a4d8b844d1c98a264e1e031a70e218d38390c69c94622ce4a113671530a4b931444bc5482a3e2a1151f1428a8f8a90527c548233e08431bf15a28d84c26c8e26130cf136291c4a4e89924ad1469261364c96291664b10cb3258265992c5226c9229176499c03724257545203b6a2949d131480ed98a48d25c5203b2e290b6549495a28ca58265952c1326a9209975495a291a4a5348d2469a469285d23484ae91a40c758d2568a2690b1553495a099a42744cd24702e69229173481c8b9a4ad142d256885692b441b495a08da4ac146d2548a36929451b491a28da4ad146d2168a3692b403b4904cb3a4a2455d251226e9209177494c01fa582691b2a1348d9309a46c902da8e4826d0f2364b065196583285b2c194ad0545a164386d234a50e91a428f4852947a11eaa8303e46c195328e0c0f9584603bac2309d551184aea88c077544693a2623234971180ecb88c2d9524613ca92303e549181f2348cad14646338632349d4451847aa28d275094611ea4a3285d251a4d2528d07519468338ca301dc651b04cb28c03d594601baca300bd651a4ea0a8ca17454613a8aa3095c55180ee2a8ca16554611aaaa3085d551806eaa8d2740d4691a26a36099351942c9a8c0761d464132ea32059751806cba8d269234613c89a308e54d1a4e2168d2690b4613c85a301e46d1b148b0cd4703866c2856331560c99a8e114ccce01a664696a0b234b30591a4b82c0765c166c5a10b0b6548586a70c2cd8a461654ca30b2d0d18591a68c2c98b46163b0630b1c4b185b148b22d8865916c132c8b0a35545841eaa2c08f5516c31468b6291345b10c9a2d8264d164522e8b2219745904cba2c98a4716544a38b282d1c591168e2d274505616ca82b095d415a4d0e0ad2744856568a42b294d21591a690aca17485612ba42b6291615a0e8b0ad86258564692c2b6219615b04cb0ad066585603b2c2b034d615818eb0ac05758565a1c22b294e11586a708ac8d3445650ba22b095c51591a4a8aca16545603b2a2b0b1551581a6a8ac2475456063aa2b085d51580aea8ac862d4564296a2b01cb515b0c518ad8a44c5691a262b618931591a498ad8864c56923262b6099315942c98ac862cc56429662b01cb315b0c158ac8d21c564702e2b234171581e0b8ac8a45c564612e2b21897159124b8ac8525c564692e2b034971580e4b8ac8865c560632e2b2099715902cb8ac0565c5601b2e2b2b45095953284ac2d9425616c892b2b414959530a4ac2d8525613c292b03e149585a2a4ac2c9525614ca92b096549585b2a4ac0d95256568852b2b4419586a30cacac14656548a32b234519595a01cad247115691628ab6099455841ea2ad2470956c1324ab281d255b0c432ad82619568330cab411c655b048b2ad8225956c032cab4099655b04cb2ac826595692382ab6099155940e8aac24715565122aab2819555904caaac2075556c3106ab4918355b04c1aad8244d5691226ab2891355b0449aad8064d5690326ab2819355a04c9aad8264d5641326ab2188755904c3aac8245d564112eab2019755904cbaac0265d5651429ab29803d5b148a0eca99490e54ca28762a134395309a1c199542ec5428372a615079530a0bca90545e4486a1f624141fb12088fc890547e4086a3f
def bias1037 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1037 : pool1037 = values yy1037 := by decide +kernel
theorem total1037 : bias1037 = high yy1037 := by decide +kernel
theorem count1037 : 466=yy1037.length := by decide +kernel
def chartx1037w1 : Bins := [labels 4 0x14e014701010100,labels 12 0x193014301420136013301310123011100ff00f800f700b4,labels 10 0x19e0151014901480146014100fc00fb00fa000d]
theorem inspectx1037w1 : compactInspect dd1037 pool1037 bias1037 466 3278379 431 2 418 5 chartx1037w1 := by decide +kernel
theorem blockx1037w1 : Blocked dd1037 yy1037 5 431 := singleStep smallD1037 smallY1037 shaped1037 total1037 count1037 inspectx1037w1 blockx1037w2
def chartx1037w0 : Bins := [labels 42 0x1a0019a0199019801920191018e01770160015d015c01550150014c01460135012a0124011c011901130112010a0106010300fc00da00d900d800d700be008f008b008a003b00320030002f002e002d000e0008,labels 32 0x190018b0186018401520134012f012e012d012c012b01280126012501210120011f01140101010000ff00fe00fd00f700f600f500aa00a900a800350031002e,labels 6 0x18f01850133013000b40038]
theorem inspectx1037w0 : compactInspect dd1037 pool1037 bias1037 466 19407371 466 2 431 5 chartx1037w0 := by decide +kernel
theorem blockx1037w0 : Blocked dd1037 yy1037 5 466 := singleStep smallD1037 smallY1037 shaped1037 total1037 count1037 inspectx1037w0 blockx1037w1
theorem thin1037 : Thin dd1037 yy1037 5 := finalRows smallY1037 blockx1037w0
def omit1037 : Bucket := []
def perm1037 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,418,22,23,24,25,26,27,28,29,30,31,32,33,419,34,35,36,420,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,431,432,433,63,434,64,65,435,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,421,85,86,422,87,88,89,90,91,92,93,94,95,96,423,424,97,98,99,100,425,101,102,103,104,105,426,436,106,427,107,108,109,110,437,111,438,439,428,112,440,429,113,441,442,114,430,115,116,117,118,443,119,120,121,122,444,445,123,446,124,447,125,126,448,449,450,127,451,452,128,129,453,454,455,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,456,171,457,458,172,173,174,459,460,175,461,176,462,177,178,179,180,181,182,183,463,184,464,465,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417]
theorem choice1037 : Span.exactList Quick.yy1037 omit1037 yy1037 perm1037 := by decide +kernel
theorem limit1037 : Span.Limit 12 5 Fast.src1037 := by
  apply Span.submit iso1037 Quick.cover1037 smallY1037 choice1037 thin1037
  simp [omit1037]
#print axioms limit1037
def dd1038 : Bucket := Quick.dd1038
def yy1038 : Bucket := Quick.yy1038
theorem iso1038 : Span.HOK 12 Fast.src1038 dd1038 [] := by decide +kernel
theorem smallD1038 : Tall.Small dd1038 := by
  have a : dd1038.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1038 : Tall.Small yy1038 := by
  have a : yy1038.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1038 : Tall.Proof := (.done [1,1,1,1,1,1,1,4,1,4,4,4,4,2,1,4,4,4,4,4,6,2,4,4,4,4,4,4,4,4,4,4,4,2,2,1,4,4,4,4,4,1,2,1,1,1,1,4,1,8,1,8,1,3,1,1,1,8,1,8,1,1,1,4,2,6,4,2,2,2,4,8,4,2,2,1,1,8,2,2,2,4,2,1,2,2,4,2,2,1,1,1,8,2,1,1,1,1,1,1,1,2,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,1,4,2,2,2,2,2,1,4,4,1,2,4,8,2,2,4,2,4,8,8,2,2,8,2,8,1,2,8,1,4,2,4,8,2,1,2,2,2,4,4,2,2,2,2,2,8,2])
theorem col1038 : Tall.check dd1038 (yy1038.take 167) 5 plan1038 := by decide +kernel
theorem blockx1038w0 : Blocked dd1038 yy1038 5 167 := terminal smallY1038 (by decide +kernel) (Tall.checkSound smallD1038 _ col1038)
theorem thin1038 : Thin dd1038 yy1038 5 := finalRows smallY1038 blockx1038w0
theorem limit1038 : Span.Limit 12 5 Fast.src1038 := Span.submitDirect iso1038 Quick.cover1038 thin1038
#print axioms limit1038
end Ribbon
