import Simples
import FamilyLists
import ScreenGroup74
import ScreenGroup75
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd596 : Bucket := Quick.dd596
def yy596 : Bucket := Quick.yy596
theorem iso596 : Span.HOK 12 Fast.src596 dd596 [] := by decide +kernel
theorem smallD596 : Tall.Small dd596 := by
  have a : dd596.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY596 : Tall.Small yy596 := by
  have a : yy596.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan596 : Tall.Proof := (.done [8,8,8,4,8,4,8,1,8,8,8,4,8,4,8,1,8,1,1,4,1,2,8,4,8,1,1,2,4,4,1,1,8,1,1,8,1,8,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,4,4,8,4,8,2,8,4,2,8,6,2,2,2,8,2,2,4,4,4,4,2,2,2,2,2,2,2,2,2,2,4,4,4,1,1,2,2,4,4,1,1,4,8,2,2,2,1,1,1,2,1,1,2,2,2,2,1,2,2,2,4,1,2,2,2,8,1,8,1,2,1,4,8,4,2,2,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,2,1,2,2,2,2,1,1,1,1,1,1])
theorem col596 : Tall.check dd596 (yy596.take 164) 5 plan596 := by decide +kernel
theorem blockx596w0 : Blocked dd596 yy596 5 164 := terminal smallY596 (by decide +kernel) (Tall.checkSound smallD596 _ col596)
theorem thin596 : Thin dd596 yy596 5 := finalRows smallY596 blockx596w0
theorem limit596 : Span.Limit 12 5 Fast.src596 := Span.submitDirect iso596 Quick.cover596 thin596
#print axioms limit596
def dd597 : Bucket := Quick.dd597
def yy597 : Bucket := Quick.yy597
theorem iso597 : Span.HOK 12 Fast.src597 dd597 [] := by decide +kernel
theorem smallD597 : Tall.Small dd597 := by
  have a : dd597.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY597 : Tall.Small yy597 := by
  have a : yy597.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan597 : Tall.Proof := (.done [8,8,8,2,2,8,8,8,2,4,8,8,8,2,8,8,8,8,8,2,8,2,4,1,2,2,8,8,8,8,2,2,2,1,2,2,2,1,8,8,8,8,4,2,4,2,2,8,1,16,4,4,8,1,8,8,8,8,1,1,8,8,8,8,8,2,2,2,2,1,1,8,1,8,1,2,2,8,2,1,3,2,1,1,1,1,1,1,8,1,8,2,2,2,1,1,1,1,8,1,2,2,2,2,1,1,2,1,8,8,8,8,4,1,4,1,2,2,1,2,1,1,8,8,2,1,4,16,1,1,1,4,4,8,4,2,2,2,4,2,4,4,1,2,4,4,2,4,8,1,1,1,1,2,8,1,1,1,8,1,8,16,16,16,1,8,4,8,8,2,2,2,2,8,4,1,1,1,1,1,1,1,1,4,1])
theorem col597 : Tall.check dd597 (yy597.take 185) 5 plan597 := by decide +kernel
theorem blockx597w0 : Blocked dd597 yy597 5 185 := terminal smallY597 (by decide +kernel) (Tall.checkSound smallD597 _ col597)
theorem thin597 : Thin dd597 yy597 5 := finalRows smallY597 blockx597w0
theorem limit597 : Span.Limit 12 5 Fast.src597 := Span.submitDirect iso597 Quick.cover597 thin597
#print axioms limit597
def dd598 : Bucket := Quick.dd598
def yy598 : Bucket := Quick.yy598
theorem iso598 : Span.HOK 12 Fast.src598 dd598 [] := by decide +kernel
theorem smallD598 : Tall.Small dd598 := by
  have a : dd598.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY598 : Tall.Small yy598 := by
  have a : yy598.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan598 : Tall.Proof := (.done [1,1,1,1,9,3,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,8,8,2,2,2,2,2,2,2,4,2,1,1,1,1,1,1,1,1,1,1,1,4,1,1,8,8,8,8,8,2,4,2,1,1,1,4,2,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1,4,4,2,4,4,4,4,4,4,4,2,4,4,4,4,1,1,1,1,1,1,1,1,1,2,1,1,1,4,4,1,1,1,1,1,1,1,16,1,2,8,2,4,8,1,1,1,1,1,8,8,1,1,4,8,4,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,8,1,8,4,4,8,8,4,4,4,4,4,1,8,1,2,1,1,1,8,1,4])
theorem col598 : Tall.check dd598 (yy598.take 215) 5 plan598 := by decide +kernel
theorem blockx598w0 : Blocked dd598 yy598 5 215 := terminal smallY598 (by decide +kernel) (Tall.checkSound smallD598 _ col598)
theorem thin598 : Thin dd598 yy598 5 := finalRows smallY598 blockx598w0
theorem limit598 : Span.Limit 12 5 Fast.src598 := Span.submitDirect iso598 Quick.cover598 thin598
#print axioms limit598
def dd599 : Bucket := Quick.dd599
def yy599 : Bucket := Quick.yy599
theorem iso599 : Span.HOK 12 Fast.src599 dd599 [] := by decide +kernel
theorem smallD599 : Tall.Small dd599 := by
  have a : dd599.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY599 : Tall.Small yy599 := by
  have a : yy599.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan599 : Tall.Proof := (.done [2,2,8,8,4,8,8,8,2,2,2,2,2,8,8,8,8,1,16,1,2,2,2,2,8,1,2,1,2,4,2,2,2,8,4,2,8,8,2,2,2,8,8,8,8,8,8,4,4,1,2,16,2,1,1,2,1,16,16,2,2,2,4,4,4,4,1,1,16,8,8,2,2,2,1,1,1,1,2,1,4,1,4,4,4,4,1,4,8,1,1,1,1,1,1,1,1,3,1,2,2,1,1,1,2,1,1,1,1,2,1,17,7,5,1,3,1,1,3,1,1,1,3,1,2,2,1,3,1,1,2,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,2,2,2,1,16,16,16,1,2,2,2,1,1,1,4,2,1,1,1,3,1,1,2,1,1,1,1,1,1,4,1,1,1,1,1,1,16,1,3,1,2,1,1,2,1,1,2,1,1,1,4,1,1,1,3,1,1,1,16,16,1,1,1,3,1,1,1,1,2,1,1,1,1,1,1,1,1,1,4,1,1,1,4,8,16,16,16,1,3,2,1,2,1,2,2,1,1,1,1,1,1,16,1,1,4,16,1,1,1,1,1,16,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,4,16,16,1,2,1,16,16,1,1,4,1,4,16,16,16,16,16,4,1,1,1,1])
theorem col599 : Tall.check dd599 (yy599.take 341) 5 plan599 := by decide +kernel
theorem blockx599w0 : Blocked dd599 yy599 5 341 := terminal smallY599 (by decide +kernel) (Tall.checkSound smallD599 _ col599)
theorem thin599 : Thin dd599 yy599 5 := finalRows smallY599 blockx599w0
theorem limit599 : Span.Limit 12 5 Fast.src599 := Span.submitDirect iso599 Quick.cover599 thin599
#print axioms limit599
def dd600 : Bucket := Quick.dd600
def yy600 : Bucket := Quick.yy600
theorem iso600 : Span.HOK 12 Fast.src600 dd600 [] := by decide +kernel
theorem smallD600 : Tall.Small dd600 := by
  have a : dd600.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY600 : Tall.Small yy600 := by
  have a : yy600.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan600 : Tall.Proof := (.done [1,16,2,2,1,1,8,1,8,1,1,1,2,2,2,1,1,1,2,4,4,4,4,4,4,4,4,4,16,16,16,2,16,1,4,8,1,8,8,8,8,8,2,8,2,2,2,2,2,2,2,1,8,2,2,8,8,2,2,2,8,8,8,8,8,2,1,1,1,1,4,4,16,1,4,4,2,2,2,2,2,18,2,2,2,2,2,2,2,2,16,16,2,2,2,2,2,1,2,2,1,2,2,10,2,2,8,2,16,2,16,2,2,16,1,1,1,16,16,16,2,16,2,2,2,16,2,16,16,16,2,16,2,2,2,1,2,2,16,8,2,1,16,8,8,8,2,1,2,2,8,2,2,1,2,1,1,1,8,2,1,1,2,16,2,2,1,2,2,16,2,2,8,8,8,8,8,8,2,8,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,12,4,4,12,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,16,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,2,2,1,2,2,4,1,3,1,1,4,4,1,1,4,4,4,1,1,4,12,4,4,4,4,4,4,4,2,6,2,2,4,4,2,1,4,4,4,2,2,4,1,4,4,2,2,2,2,2,16,4,4,4,2,2,16,16,4,4,4,4,4,4,5,1,1,4,4,1,1,4,4,4,8,1,4,4,4,1,4,4,4,8,4,4,4,4,4,2,8,2,8,2,2,1,8,4,4,2,2,8,2,2,6,2,2,2,2,2,2,4,4,4,2,8,2,2,2,4,4,8,2,4])
theorem col600 : Tall.check dd600 (yy600.take 381) 5 plan600 := by decide +kernel
theorem blockx600w0 : Blocked dd600 yy600 5 381 := terminal smallY600 (by decide +kernel) (Tall.checkSound smallD600 _ col600)
theorem thin600 : Thin dd600 yy600 5 := finalRows smallY600 blockx600w0
theorem limit600 : Span.Limit 12 5 Fast.src600 := Span.submitDirect iso600 Quick.cover600 thin600
#print axioms limit600
def dd601 : Bucket := Quick.dd601
def yy601 : Bucket := Quick.yy601
theorem iso601 : Span.HOK 12 Fast.src601 dd601 [] := by decide +kernel
theorem smallD601 : Tall.Small dd601 := by
  have a : dd601.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY601 : Tall.Small yy601 := by
  have a : yy601.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan601 : Tall.Proof := (.done [1,8,4,16,4,4,8,4,2,4,4,4,4,4,4,16,4,4,4,4,4,4,1,4,4,8,8,8,1,1,1,8,1,8,8,1,1,8,8,8,8,8,8,8,1,2,2,16,4,2,2,16,2,4,4,4,2,8,4,4,8,1,16,2,16,1,2,2,2,2,1,2,2,4,2,2,2,2,16,2,8,1,4,1,1,1,1,1,1,1,1,1,1,1,1,16,1,2,4,1,1,1,2,2,2,2,6,2,2,2,4,2,2,2,2,2,2,2,2,2,1,2,2,1,1,1,4,2,2,1,2,2,4,2,4,4,4,4,1,1,1,1,8,1,8,8,1,1,16,1,2,2,1,1,16,1,1,2,1,1,1,1,1,16,1,1,2,8,1,8,1,1,8,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,2,1,1,1,4,1,1,1,1,1,8,1,4])
theorem col601 : Tall.check dd601 (yy601.take 208) 5 plan601 := by decide +kernel
theorem blockx601w0 : Blocked dd601 yy601 5 208 := terminal smallY601 (by decide +kernel) (Tall.checkSound smallD601 _ col601)
theorem thin601 : Thin dd601 yy601 5 := finalRows smallY601 blockx601w0
theorem limit601 : Span.Limit 12 5 Fast.src601 := Span.submitDirect iso601 Quick.cover601 thin601
#print axioms limit601
def dd602 : Bucket := Quick.dd602
def yy602 : Bucket := Quick.yy602
theorem iso602 : Span.HOK 12 Fast.src602 dd602 [] := by decide +kernel
theorem smallD602 : Tall.Small dd602 := by
  have a : dd602.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY602 : Tall.Small yy602 := by
  have a : yy602.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan602 : Tall.Proof := (.done [4,8,8,8,1,8,4,8,8,8,8,8,8,4,4,1,1,1,1,1,8,1,1,1,8,2,2,2,2,2,4,2,2,2,2,2,2,4,4,2,2,1,1,2,2,2,4,2,2,2,2,1,2,1,2,2,2,1,1,2,1,2,2,4,8,4,2,2,4,2,1,2,1,4,4,4,8,4,8,4,4,4,2,2,2,4,4,4,4,4,2,1,1,2,2,2,1])
theorem col602 : Tall.check dd602 (yy602.take 97) 5 plan602 := by decide +kernel
theorem blockx602w0 : Blocked dd602 yy602 5 97 := terminal smallY602 (by decide +kernel) (Tall.checkSound smallD602 _ col602)
theorem thin602 : Thin dd602 yy602 5 := finalRows smallY602 blockx602w0
theorem limit602 : Span.Limit 12 5 Fast.src602 := Span.submitDirect iso602 Quick.cover602 thin602
#print axioms limit602
def dd603 : Bucket := Quick.dd603
def yy603 : Bucket := Quick.yy603
theorem iso603 : Span.HOK 12 Fast.src603 dd603 [] := by decide +kernel
theorem smallD603 : Tall.Small dd603 := by
  have a : dd603.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY603 : Tall.Small yy603 := by
  have a : yy603.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan603 : Tall.Proof := (.done [2,8,2,2,2,4,4,4,8,4,4,4,2,4,4,4,4,4,4,4,4,4,4,2,4,2,2,8,1,4,1,4,1,4,4,4,1,8,8,4,4,4,4,1,4,2,4,4,2,2,4,16,2,8,8,1,8,8,8,8,8,8,8,2,8,16,8,16,8,1,8,1,1,8,1,1,1,8,8,8,1,4,1,16,16,16,8,8,8,4,8,8,8,1,4,8,4,1,4,4,2,2,2,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,2,16,1,1,1])
theorem col603 : Tall.check dd603 (yy603.take 154) 5 plan603 := by decide +kernel
theorem blockx603w0 : Blocked dd603 yy603 5 154 := terminal smallY603 (by decide +kernel) (Tall.checkSound smallD603 _ col603)
theorem thin603 : Thin dd603 yy603 5 := finalRows smallY603 blockx603w0
theorem limit603 : Span.Limit 12 5 Fast.src603 := Span.submitDirect iso603 Quick.cover603 thin603
#print axioms limit603
def dd604 : Bucket := Quick.dd604
def yy604 : Bucket := Quick.yy604
theorem iso604 : Span.HOK 12 Fast.src604 dd604 [] := by decide +kernel
theorem smallD604 : Tall.Small dd604 := by
  have a : dd604.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY604 : Tall.Small yy604 := by
  have a : yy604.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan604 : Tall.Proof := (.done [1,4,1,1,1,2,2,2,2,4,2,2,2,2,4,2,2,16,2,2,2,1,1,4,1,1,8,1,8,1,1,4,1,1,1,4,1,1,4,1,2,3,1,2,2,1,1,1,1,1,1,1,1,4,4,1,1,1,4,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,2,1,4,2,2,1,1,1,4,4,1,4,4,4,1,8,2,2,2,2,8,8,2,2,2,2,2,2,1,8,4,8,1,8,2,4,2,1,8,1,4,1,1,1,2,4,4,4,4,1,2,1,1,2,8,8,4,4,4,2,2,1,1,2,4,2,3,1,1,2,1,1,2,1,1,2,1,1,2,1,3,2,1,2,1,2,1,1,1,1,3,1,1,2,1,1,2,1,1,8,1,1,2,1,1,1,2,2,8,8,2,1,1,1,8,8,8,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem col604 : Tall.check dd604 (yy604.take 234) 5 plan604 := by decide +kernel
theorem blockx604w0 : Blocked dd604 yy604 5 234 := terminal smallY604 (by decide +kernel) (Tall.checkSound smallD604 _ col604)
theorem thin604 : Thin dd604 yy604 5 := finalRows smallY604 blockx604w0
theorem limit604 : Span.Limit 12 5 Fast.src604 := Span.submitDirect iso604 Quick.cover604 thin604
#print axioms limit604
def dd605 : Bucket := Quick.dd605
def yy605 : Bucket := Quick.yy605
theorem iso605 : Span.HOK 12 Fast.src605 dd605 [] := by decide +kernel
theorem smallD605 : Tall.Small dd605 := by
  have a : dd605.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY605 : Tall.Small yy605 := by
  have a : yy605.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan605 : Tall.Proof := (.done [4,4,4,4,4,4,4,1,4,4,8,2,4,4,4,4,8,1,1,4,8,8,2,4,4,8,4,4,4,4,1,4,4,4,4,1,4,4,4,4,2,2,6,2,2,2,2,2,4,2,2,4,4,8,2,4,2,2,2,4,2,2,2,1,2,2,2,8,4,1,1,4,1,2,2,2,2,1,1,2,2,2,2,1,2,2,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,8,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,3,1,2,1,2,1,1,2,1,1,1,2,1,1,1,1,1,2,2,2,2,2,1,1,1,1,2,2,1,2,4,2,2,4,1,1,1,1,1,1,4,2,2,2,2,2,2,2,2])
theorem col605 : Tall.check dd605 (yy605.take 184) 5 plan605 := by decide +kernel
theorem blockx605w0 : Blocked dd605 yy605 5 184 := terminal smallY605 (by decide +kernel) (Tall.checkSound smallD605 _ col605)
theorem thin605 : Thin dd605 yy605 5 := finalRows smallY605 blockx605w0
theorem limit605 : Span.Limit 12 5 Fast.src605 := Span.submitDirect iso605 Quick.cover605 thin605
#print axioms limit605
def dd606 : Bucket := Quick.dd606
def yy606 : Bucket := Quick.yy606
theorem iso606 : Span.HOK 12 Fast.src606 dd606 [] := by decide +kernel
theorem smallD606 : Tall.Small dd606 := by
  have a : dd606.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY606 : Tall.Small yy606 := by
  have a : yy606.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan606 : Tall.Proof := (.done [2,2,8,8,2,8,2,1,8,8,8,2,2,2,2,2,2,8,16,16,16,2,1,16,8,4,6,2,2,2,8,4,4,2,4,4,2,2,4,2,8,2,2,8,8,2,1,1,4,4,1,4,4,6,2,4,2,8,4,2,4,4,2,1,8,4,2,2,4,6,2,4,2,8,2,8,4,4,4,2,4,4,4,2,2,1,1,2,2,4,2,4,2,4,4,8,4,4,4,4,4,4,2,2,2,2,8,8,2,2,2,2,2,4,8,1,4,4,4,4,1,4,8,4,1,1,8,4,16,1,1,2,1,1,8,4,4,12,8,4,8,24,8,8,8,8,24,8,8,8,8,4,8,8,2,6,2,4,2,2,2,8,4,8,8,2,8,8,8,4,2,4,8,8,2,2,4,2,4,8,8,4,4,4,4,8,8,4,8,4,4,8,16,4,4,2,2,2,2,2,8,2,1,2,2,2,8,1,2,2,4,16,4,4,2,8,4,4,4,8,2,6,2,2,2,4,2,2,4,2,2,4,2,4,2,2,2,2,2,2,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,6,2,4,2,2,8,2,4,8,8,2,2,4,2,1,1,1,4,4,1,2,2,1])
theorem col606 : Tall.check dd606 (yy606.take 317) 5 plan606 := by decide +kernel
theorem blockx606w0 : Blocked dd606 yy606 5 317 := terminal smallY606 (by decide +kernel) (Tall.checkSound smallD606 _ col606)
theorem thin606 : Thin dd606 yy606 5 := finalRows smallY606 blockx606w0
theorem limit606 : Span.Limit 12 5 Fast.src606 := Span.submitDirect iso606 Quick.cover606 thin606
#print axioms limit606
def dd607 : Bucket := Quick.dd607
def yy607 : Bucket := Quick.yy607
theorem iso607 : Span.HOK 12 Fast.src607 dd607 [] := by decide +kernel
theorem smallD607 : Tall.Small dd607 := by
  have a : dd607.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY607 : Tall.Small yy607 := by
  have a : yy607.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan607 : Tall.Proof := (.done [2,2,2,8,8,8,8,2,2,2,4,4,4,1,16,1,2,1,1,8,8,8,1,3,2,1,1,1,1,1,1,2,2,2,2,8,2,8,1,8,2,8,1,1,1,8,2,2,2,8,2,2,2,2,2,2,2,2,2,8,8,4,1,8,2,8,8,8,2,2,2,2,2,2,2,2,2,8,1,2,4,2,2,2,2,2,4,4,2,4,4,4,4,2,4,8,8,8,4,4,8,1,8,8,4,8,2,2,2,4,2,4,4,2,4,4,4,4,4,4,4,2,4,2,2,4,4,1,4,4,4,4,1,4,4,1,4,4,1,1,1,2,2,2,1,1,1,8,1,1,8,1,8,8,8,8,1,8,2,1,8,8,4,1,1,1,1,1,1,1,1,2,1,1])
theorem col607 : Tall.check dd607 (yy607.take 174) 5 plan607 := by decide +kernel
theorem blockx607w0 : Blocked dd607 yy607 5 174 := terminal smallY607 (by decide +kernel) (Tall.checkSound smallD607 _ col607)
theorem thin607 : Thin dd607 yy607 5 := finalRows smallY607 blockx607w0
theorem limit607 : Span.Limit 12 5 Fast.src607 := Span.submitDirect iso607 Quick.cover607 thin607
#print axioms limit607
end Ribbon
