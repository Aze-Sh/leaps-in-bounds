import Simples
import FamilyLists
import ScreenGroup79
import ScreenGroup80
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd632 : Bucket := Quick.dd632
def yy632 : Bucket := Quick.yy632
theorem iso632 : Span.HOK 12 Fast.src632 dd632 [] := by decide +kernel
theorem smallD632 : Tall.Small dd632 := by
  have a : dd632.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY632 : Tall.Small yy632 := by
  have a : yy632.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan632 : Tall.Proof := (.done [4,4,4,4,2,1,1,16,2,2,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,3,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,16,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,8,2,1,2,1,3,1,3,1,1,3,1,1,1,1,1,16,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,2,2,2,2,4,16,4,2,2,2,2,2,4,16,4,2,8,2,1,1,1,4,2,2,8,1,1,1,1,1,1,1,2,2,8,1,1,1,1,1,1,1,2,8,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,16,16,16,2,1,1,2,16,4,2,1,1,1,1,1,1,4,4,4,4,2,4,4,16,4,4,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,2,8,1,8,2,4,16,4,8,1,1,1,4,16,4,4,4,4,4,1,1,4,4,1,1,2,8,4,1,1,3,1,1,1,1,1,1,16,1,1,1,1,2,1,4,4,4,4,2,2,2,2,2,2,2,8,2,2,2,2,16,2,16,16,16,4,8,8,8,8,8,8,8,16,1,3,1,16,1,1,1,1,2,2,2,2,8,1,1,1,16,1,1,1,2,2,16,1,16,16,16,2,4,1,1,8,4,4,8,4,8,1,4,4,4,16,16,16,1,4,4,4,4,4,1,4,4,4,1,1,1,1,8,4,4,4,4,4,4,4,4,4,4,8,8,8,4,1,1,4,16,16,8,8,8,1])
theorem col632 : Tall.check dd632 (yy632.take 423) 5 plan632 := by decide +kernel
theorem blockx632w0 : Blocked dd632 yy632 5 423 := terminal smallY632 (by decide +kernel) (Tall.checkSound smallD632 _ col632)
theorem thin632 : Thin dd632 yy632 5 := finalRows smallY632 blockx632w0
theorem limit632 : Span.Limit 12 5 Fast.src632 := Span.submitDirect iso632 Quick.cover632 thin632
#print axioms limit632
def dd633 : Bucket := Quick.dd633
def yy633 : Bucket := Quick.yy633
theorem iso633 : Span.HOK 12 Fast.src633 dd633 [] := by decide +kernel
theorem smallD633 : Tall.Small dd633 := by
  have a : dd633.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY633 : Tall.Small yy633 := by
  have a : yy633.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan633 : Tall.Proof := (.done [1,1,1,2,1,2,3,1,1,3,1,1,2,1,2,3,2,1,1,2,1,1,1,2,2,2,1,1,1,3,1,1,1,1,1,1,1,1,2,2,2,8,8,8,2,3,8,2,1,2,8,8,8,4,1,2,2,2,2,2,2,1,2,2,8,1,2,1,1,4,2,2,2,2,2,2,2,2,2,2,2,8,1,2,2,8,1,4,4,4,1,8,8,2,4,2,2,8,4,1,8,8,8,1,1,1,3,1,1,1,1,2,1,1,1,8,2,2,1,8,16,1,4,1,16,1,4,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,2,2,2,2,4,2,2,2,2,2,2,2,2,2,1,1,1,4,1,4,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,2,8,8,2,8,2,8,2,1,2,1,1,1,1,1,2,1,1,1,8,8,1,8,8,1,1,1,1,4,1,1,1,1,1,4,4,1,1,1,1,1])
theorem col633 : Tall.check dd633 (yy633.take 262) 5 plan633 := by decide +kernel
theorem blockx633w0 : Blocked dd633 yy633 5 262 := terminal smallY633 (by decide +kernel) (Tall.checkSound smallD633 _ col633)
theorem thin633 : Thin dd633 yy633 5 := finalRows smallY633 blockx633w0
theorem limit633 : Span.Limit 12 5 Fast.src633 := Span.submitDirect iso633 Quick.cover633 thin633
#print axioms limit633
def dd634 : Bucket := Quick.dd634
def yy634 : Bucket := Quick.yy634
theorem iso634 : Span.HOK 12 Fast.src634 dd634 [] := by decide +kernel
theorem smallD634 : Tall.Small dd634 := by
  have a : dd634.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY634 : Tall.Small yy634 := by
  have a : yy634.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan634 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,16,16,16,1,1,3,1,1,3,1,1,1,1,1,3,16,1,1,1,1,1,1,1,16,1,1,1,1,2,16,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,2,1,2,1,1,8,1,16,16,1,16,1,1,1,1,3,1,1,1,1,1,1,16,16,16,2,1,8,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,3,1,1,1,1,1,1,1,1,1,2,1,16,2,2,3,1,2,2,1,1,1,16,1,1,2,1,1,1,2,2,8,1,3,1,2,2,2,1,2,1,1,1,2,2,2,1,1,2,2,16,2,2,16,2,8,16,2,8,8,2,8,1,2,16,2,2,16,2,16,2,8,2,1,4,2,2,8,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,8,2,2,2,2,16,2,2,2,18,2,2,16,2,2,2,2,2,4,8,2,8,2,2,2,2,2,2,8,8,8,2,2,2,2,4,8,2,2,2,2,2,8,8,2,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,4,1,4,4,1,1,4,4,4,4,4,4,2,4,4,4,2,2,2,1,1,4,2,6,2,2,4,2,2,2,2,2,2,2,1,2,2,1,2,4,2,2,2,2,2,2,16,8,8,8,2,4,4,2,2,8])
theorem col634 : Tall.check dd634 (yy634.take 332) 5 plan634 := by decide +kernel
theorem blockx634w0 : Blocked dd634 yy634 5 332 := terminal smallY634 (by decide +kernel) (Tall.checkSound smallD634 _ col634)
theorem thin634 : Thin dd634 yy634 5 := finalRows smallY634 blockx634w0
theorem limit634 : Span.Limit 12 5 Fast.src634 := Span.submitDirect iso634 Quick.cover634 thin634
#print axioms limit634
def dd635 : Bucket := Quick.dd635
def yy635 : Bucket := Quick.yy635
theorem iso635 : Span.HOK 12 Fast.src635 dd635 [] := by decide +kernel
theorem smallD635 : Tall.Small dd635 := by
  have a : dd635.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY635 : Tall.Small yy635 := by
  have a : yy635.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan635 : Tall.Proof := (.done [4,4,8,8,8,4,8,1,4,8,1,1,1,1,4,2,4,1,3,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,4,4,4,8,4,4,1,8,4,4,4,1,1,1,4,1,8,8,8,8,8,8,1,1,2,8,1,1,8,1,8,1,8,1,1,1,1,1,8,1,16,2,2,2,4,2,2,1,2,4,2,2,1,1,2,1,4,8,16,8,8,8,8,8,8,8,8,2,16,2,2,4,8,8,8,8,8,4,16,2,8,2,2,1,1,1,1,1,1,1,1,16,1,1,16,1,2,2,16,2,2,1,4,8,8,8,8,8,4,8,2,2,4])
theorem col635 : Tall.check dd635 (yy635.take 161) 5 plan635 := by decide +kernel
theorem blockx635w0 : Blocked dd635 yy635 5 161 := terminal smallY635 (by decide +kernel) (Tall.checkSound smallD635 _ col635)
theorem thin635 : Thin dd635 yy635 5 := finalRows smallY635 blockx635w0
theorem limit635 : Span.Limit 12 5 Fast.src635 := Span.submitDirect iso635 Quick.cover635 thin635
#print axioms limit635
def dd636 : Bucket := Quick.dd636
def yy636 : Bucket := Quick.yy636
theorem iso636 : Span.HOK 12 Fast.src636 dd636 [] := by decide +kernel
theorem smallD636 : Tall.Small dd636 := by
  have a : dd636.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY636 : Tall.Small yy636 := by
  have a : yy636.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan636 : Tall.Proof := (.done [1,1,1,1,1,1,4,1,4,1,8,4,2,1,1,4,1,1,4,4,4,4,8,4,4,4,1,4,1,4,1,1,1,1,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,16,4,4,16,16,16,8,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,8,1,1,1,1,1,8,4,4,4,2,2,2,16,16,16,4,8,1,1,1,16,8,8,8,8,16,1,16,8,1,16,8,8,16,8,8,8,2,2,2,16,8,2,1,4,16,16,16,16,16,16,8,1,3,8,16,8,8,16,2,1,2,2,8,4,2,4,2,16,2,1,1,1,16,8,8,1,8,2,16,1,16,16,8,8,8,1,1,1,1,1,8,1,4,2,2,16,16,2,8,8,2])
theorem col636 : Tall.check dd636 (yy636.take 185) 5 plan636 := by decide +kernel
theorem blockx636w0 : Blocked dd636 yy636 5 185 := terminal smallY636 (by decide +kernel) (Tall.checkSound smallD636 _ col636)
theorem thin636 : Thin dd636 yy636 5 := finalRows smallY636 blockx636w0
theorem limit636 : Span.Limit 12 5 Fast.src636 := Span.submitDirect iso636 Quick.cover636 thin636
#print axioms limit636
def dd637 : Bucket := Quick.dd637
def yy637 : Bucket := Quick.yy637
theorem iso637 : Span.HOK 12 Fast.src637 dd637 [] := by decide +kernel
theorem smallD637 : Tall.Small dd637 := by
  have a : dd637.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY637 : Tall.Small yy637 := by
  have a : yy637.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan637 : Tall.Proof := (.done [4,4,4,8,8,1,1,1,1,1,1,8,1,1,1,1,2,1,2,1,2,2,2,4,16,1,1,1,1,1,1,1,1,16,1,4,4,4,2,1,2,2,2,2,2,2,2,2,8,8,1,1,2,1,2,3,1,1,16,1,1,1,1,1,1,2,1,1,1,1,1,1,1,8,8,1,2,1,1,4,1,2,1,2,1,1,1,1,1,1,1])
theorem col637 : Tall.check dd637 (yy637.take 91) 5 plan637 := by decide +kernel
theorem blockx637w0 : Blocked dd637 yy637 5 91 := terminal smallY637 (by decide +kernel) (Tall.checkSound smallD637 _ col637)
theorem thin637 : Thin dd637 yy637 5 := finalRows smallY637 blockx637w0
theorem limit637 : Span.Limit 12 5 Fast.src637 := Span.submitDirect iso637 Quick.cover637 thin637
#print axioms limit637
def dd638 : Bucket := Quick.dd638
def yy638 : Bucket := Quick.yy638
theorem iso638 : Span.HOK 12 Fast.src638 dd638 [] := by decide +kernel
theorem smallD638 : Tall.Small dd638 := by
  have a : dd638.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY638 : Tall.Small yy638 := by
  have a : yy638.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan638 : Tall.Proof := (.done [1,1,1,1,8,1,8,2,2,2,1,2,1,1,1,8,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,2,2,2,8,2,2,2,2,2,2,2,2,4,8,8,1,2,2,2,8,2,2,4,4,8,8,8,8,8,2,2,8,8,8,2,8,8,2,8,8,8,2,2,1,1,1,1,2,8,2,2,2,2,2,2,2,2,2,2,2,8,8,1,1,2,1,1,1,1,1,2,2,1,3,1,1,1,1,2,1,8,2,2,8,2,8,2,2,8,2,2,8,2,2,2,2,2,2,8,4,4,2,4,2,2,2,4,4,1,2,8,8,2,2,8,2,2,2,2,4,4,2,2,2,1,1,1,1,8,1,1,1,1,2,2,2,1,1,4,8,8,2,2,8,4,4])
theorem col638 : Tall.check dd638 (yy638.take 186) 5 plan638 := by decide +kernel
theorem blockx638w0 : Blocked dd638 yy638 5 186 := terminal smallY638 (by decide +kernel) (Tall.checkSound smallD638 _ col638)
theorem thin638 : Thin dd638 yy638 5 := finalRows smallY638 blockx638w0
theorem limit638 : Span.Limit 12 5 Fast.src638 := Span.submitDirect iso638 Quick.cover638 thin638
#print axioms limit638
def dd639 : Bucket := Quick.dd639
def yy639 : Bucket := Quick.yy639
theorem iso639 : Span.HOK 12 Fast.src639 dd639 [] := by decide +kernel
theorem smallD639 : Tall.Small dd639 := by
  have a : dd639.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY639 : Tall.Small yy639 := by
  have a : yy639.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan639 : Tall.Proof := (.done [1,1,3,1,1,1,1,1,1,1,2,16,1,3,1,3,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,4,12,8,4,8,4,8,8,2,1,1,2,4,8,1,4,2,1,1,1,1,1,1,1,1,1,4,2,2,1,1,4,1,1,1,1,1,1,1,8,2,8,4,1,1,1,4,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,4,1,8,4,2,2,4,2,2,1,2,8,8,8,8,2,4,1,2,2,2,4,2,6,2,2,2,1,2,2,2,2,2,2,8,2,2,1,2,2,4,2,2,2,4,2,2,2,1,2,2,2,2,2,2,2,1,2,2,1,2,2,2,2,2,2,2,4,2,4,2,2,2,2,2,2,4,4,4,2,2,2,2,4,4,4,2,2,2,2,1,2,2,1,8,8,8,2,4,2,4,2,1,2,2,8,1,2,8,4,8,1,1,2,2,1,2,4,4,4,2,2,2,2,8,2,2])
theorem col639 : Tall.check dd639 (yy639.take 257) 5 plan639 := by decide +kernel
theorem blockx639w0 : Blocked dd639 yy639 5 257 := terminal smallY639 (by decide +kernel) (Tall.checkSound smallD639 _ col639)
theorem thin639 : Thin dd639 yy639 5 := finalRows smallY639 blockx639w0
theorem limit639 : Span.Limit 12 5 Fast.src639 := Span.submitDirect iso639 Quick.cover639 thin639
#print axioms limit639
def dd640 : Bucket := Quick.dd640
def yy640 : Bucket := Quick.yy640
theorem iso640 : Span.HOK 12 Fast.src640 dd640 [] := by decide +kernel
theorem smallD640 : Tall.Small dd640 := by
  have a : dd640.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY640 : Tall.Small yy640 := by
  have a : yy640.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan640 : Tall.Proof := (.done [8,2,8,8,4,2,1,2,8,2,2,2,8,2,2,2,2,2,8,8,4,2,2,4,2,2,2,2,4,4,8,1,1,2,8,2,2,2,8,2,2,1,2,2,2,2,2,1,2,4,4,2,1,4,2,1,2,2,1,2,2,2,2,2,2,1,3,1,2,2,1,1,1,8,8,8,4,8,8,8,1,1,1,1,1,2,2,6,4,4,8,4,2,2,4,2,4,8,8,8,2,2,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,4,8,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,4,2,2,2,4,4,2,2,4,2,2,4,2,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,8,4,12,4,4,4,4,8,4,4,4,4,4,4,4,16,4,4,4,4,2,4,4,4,2,2,4,2,4,4,2,4,4,4,2,1,8,1,8,2,1,1,1,1,1,8,8,2,1,2,1,1,2,2,1,1,4,1,1,1])
theorem col640 : Tall.check dd640 (yy640.take 231) 5 plan640 := by decide +kernel
theorem blockx640w0 : Blocked dd640 yy640 5 231 := terminal smallY640 (by decide +kernel) (Tall.checkSound smallD640 _ col640)
theorem thin640 : Thin dd640 yy640 5 := finalRows smallY640 blockx640w0
theorem limit640 : Span.Limit 12 5 Fast.src640 := Span.submitDirect iso640 Quick.cover640 thin640
#print axioms limit640
def dd641 : Bucket := Quick.dd641
def yy641 : Bucket := Quick.yy641
theorem iso641 : Span.HOK 12 Fast.src641 dd641 [] := by decide +kernel
theorem smallD641 : Tall.Small dd641 := by
  have a : dd641.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY641 : Tall.Small yy641 := by
  have a : yy641.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan641 : Tall.Proof := (.done [4,4,4,2,1,4,1,4,12,4,4,4,4,4,4,4,2,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,8,4,8,2,2,2,4,2,2,4,16,16,16,1,9,1,16,16,8,8,16,1,8,1,1,1,1,1,5,1,4,4,4,4,1,1,1,1,1,4,4,16,2,2,2,1,4,12,4,4,4,4,4,8,4,4,2,1,1,4,4,4,4,4,12,4,4,4,4,4,4,4,8,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,8,16,4,4,8,8,8,2,4,4,4,8,4,4,4,2,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,2,4,2,4,2,4,8,4,2,4,8,8,1,3,8,8,1,1,2,1,1,1,4,1,4,4,2,1,4,4,4,8,1,4,4,4,4,4,4,16,2,16,4,4,4,1,1,4,16,4,4,1,4,8,8,8,16,1,16,1,16,1,8,1,4,4,2,2,4,2,1,8,8,8,1,1,4,1,1,8,8,16,1,8,8,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,4,1,4,4,4,1,2,4,4,1,1,1,1,1,1,1,1,4,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,4,4,1,8,8,8,8,4,4,8,4,4,1,1,4,4,1,1,4,16,1,1,1,1,1,8,1,2,1,4,8,1])
theorem col641 : Tall.check dd641 (yy641.take 349) 5 plan641 := by decide +kernel
theorem blockx641w0 : Blocked dd641 yy641 5 349 := terminal smallY641 (by decide +kernel) (Tall.checkSound smallD641 _ col641)
theorem thin641 : Thin dd641 yy641 5 := finalRows smallY641 blockx641w0
theorem limit641 : Span.Limit 12 5 Fast.src641 := Span.submitDirect iso641 Quick.cover641 thin641
#print axioms limit641
def dd642 : Bucket := Quick.dd642
def yy642 : Bucket := Quick.yy642
theorem iso642 : Span.HOK 12 Fast.src642 dd642 [] := by decide +kernel
theorem smallD642 : Tall.Small dd642 := by
  have a : dd642.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY642 : Tall.Small yy642 := by
  have a : yy642.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan642 : Tall.Proof := (.done [1,1,1,4,2,2,8,16,2,8,2,1,1,1,4,1,1,1,1,1,8,1,8,1,8,1,1,1,1,8,1,4,16,3,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,2,8,2,2,2,2,10,8,8,2,2,2,16,2,2,2,2,8,2,2,2,4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,4,1,16,4,8,4,16,16,16,1,2,2,8,8,8,1,2,4,16,16,16,16,4,1,16,2,2,4,4,4,1,4,4,1,1,4,2,2,2,8,4,4,2,2,2,2,2,2,2,2,2,2,2,2,16,4,2,2,4,4,4,2,8,8,2,2,2,2,2,2,8,4,4,8,8,4,2,8,4,8,8,1,1,2,2,1,2,1,1,2,2,2,8,8,8,2,2,8,8,16,4,2,1,1,16,4,8,2,4,2,2])
theorem col642 : Tall.check dd642 (yy642.take 197) 5 plan642 := by decide +kernel
theorem blockx642w0 : Blocked dd642 yy642 5 197 := terminal smallY642 (by decide +kernel) (Tall.checkSound smallD642 _ col642)
theorem thin642 : Thin dd642 yy642 5 := finalRows smallY642 blockx642w0
theorem limit642 : Span.Limit 12 5 Fast.src642 := Span.submitDirect iso642 Quick.cover642 thin642
#print axioms limit642
def dd643 : Bucket := Quick.dd643
def yy643 : Bucket := Quick.yy643
theorem iso643 : Span.HOK 12 Fast.src643 dd643 [] := by decide +kernel
theorem smallD643 : Tall.Small dd643 := by
  have a : dd643.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY643 : Tall.Small yy643 := by
  have a : yy643.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan643 : Tall.Proof := (.done [2,2,2,2,8,2,1,8,8,8,8,2,8,2,8,8,2,1,3,2,2,1,1,1,1,1,8,1,8,8,8,2,8,1,2,2,2,8,2,8,1,1,8,1,1,8,1,8,8,8,8,8,1,1,1,2,2,1,2,1,2,2,2,2,8,1,1,16,1,1,1,1,1,2,2,8,2,2,2,2,2,2,2,1,2,2,2,4,1,1,1,1,1,1,2,1,8,2,4,4,1,2,1,8,2,4,2,1,8,8,1,1,1,1,1,2,1,1,1,2,1,16,1,1,1,16,4,1,1,1,8,1,1,1,2,1,1,2,2,2,2,2,2,2,1,1,2,2,2,2,16,2,2,2,2,2,1,16,16,4,4,4,1,2,4,1,4,4,1,4,4,1,1,4,4,1,1,1,16,2,1,16,1,16,1,1,16,4,4])
theorem col643 : Tall.check dd643 (yy643.take 189) 5 plan643 := by decide +kernel
theorem blockx643w0 : Blocked dd643 yy643 5 189 := terminal smallY643 (by decide +kernel) (Tall.checkSound smallD643 _ col643)
theorem thin643 : Thin dd643 yy643 5 := finalRows smallY643 blockx643w0
theorem limit643 : Span.Limit 12 5 Fast.src643 := Span.submitDirect iso643 Quick.cover643 thin643
#print axioms limit643
end Ribbon
