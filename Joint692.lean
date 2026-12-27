import Simples
import FamilyLists
import ScreenGroup86
import ScreenGroup87
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd692 : Bucket := Quick.dd692
def yy692 : Bucket := Quick.yy692
theorem iso692 : Span.HOK 12 Fast.src692 dd692 [] := by decide +kernel
theorem smallD692 : Tall.Small dd692 := by
  have a : dd692.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY692 : Tall.Small yy692 := by
  have a : yy692.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan692 : Tall.Proof := (.done [1,3,1,1,1,16,1,1,1,1,2,1,1,1,1,2,2,8,1,1,1,4,1,4,1,1,1,2,16,2,2,1,1,1,1,2,1,3,2,1,1,16,16,1,1,2,2,2,1,1,1,1,8,1,1,8,1,8,1,1,1,1,2,1,8,1,1,2,2,2,16,16,16,16,2,1,3,1,2,2,2,16,1,1,2,1,2,2,1,1,1,1,1,1,3,1,4,4,1,1,4,20,4,4,4,4,4,4,1,2,4,4,4,2,4,4,2,4,4,4,4,4,4,4,1,4,1,1,2,16,16,16,2,1,16,1,16,2,8,1,1,1,1,4,2,8,1,4,2,8,1,1,1,1,1,4,1,1,4,4,1,2,2,2,2,8,2,2,1,2,4,1,1,1,2,2,2,2,2,16,16,2,8,2,1,2,2,8,1,16,8,1,8,2,2,2,16,2,2,4,4,8,4])
theorem col692 : Tall.check dd692 (yy692.take 203) 5 plan692 := by decide +kernel
theorem blockx692w0 : Blocked dd692 yy692 5 203 := terminal smallY692 (by decide +kernel) (Tall.checkSound smallD692 _ col692)
theorem thin692 : Thin dd692 yy692 5 := finalRows smallY692 blockx692w0
theorem limit692 : Span.Limit 12 5 Fast.src692 := Span.submitDirect iso692 Quick.cover692 thin692
#print axioms limit692
def dd693 : Bucket := Quick.dd693
def yy693 : Bucket := Quick.yy693
theorem iso693 : Span.HOK 12 Fast.src693 dd693 [] := by decide +kernel
theorem smallD693 : Tall.Small dd693 := by
  have a : dd693.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY693 : Tall.Small yy693 := by
  have a : yy693.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan693 : Tall.Proof := (.done [1,2,2,16,6,4,2,2,2,2,2,2,2,1,1,2,2,2,2,1,4,2,2,2,2,1,1,2,2,2,2,2,2,2,2,16,2,8,2,4,4,4,4,4,4,4,4,4,4,4,4,2,8,8,8,2,4,4,8,8,1,1,2,1,1,1,2,2,1,4,4,1,3,1,2,1,2,2,1,1,2,2,1,8,2,2,1,1,1,1,2,2,1,2,1,4,2,1,1,1,1,1,4,1,1,1,1,1,1,2,16,1,2,8,2,2,4,2,4,4,1,16,1,8,4,4,1,1,3,1,1,16,4,4,16,2,1,4,1,1,1,1,4,4,4,1,1,1,1,1,2,1,2,1,1,1,1,1,1,8,1,8,1,4,4,8,8,2,8,1,1])
theorem col693 : Tall.check dd693 (yy693.take 171) 5 plan693 := by decide +kernel
theorem blockx693w0 : Blocked dd693 yy693 5 171 := terminal smallY693 (by decide +kernel) (Tall.checkSound smallD693 _ col693)
theorem thin693 : Thin dd693 yy693 5 := finalRows smallY693 blockx693w0
theorem limit693 : Span.Limit 12 5 Fast.src693 := Span.submitDirect iso693 Quick.cover693 thin693
#print axioms limit693
def dd694 : Bucket := Quick.dd694
def yy694 : Bucket := Quick.yy694
theorem iso694 : Span.HOK 12 Fast.src694 dd694 [] := by decide +kernel
theorem smallD694 : Tall.Small dd694 := by
  have a : dd694.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY694 : Tall.Small yy694 := by
  have a : yy694.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan694 : Tall.Proof := (.done [1,4,4,8,4,8,4,8,8,8,8,1,4,4,1,1,1,1,1,1,2,4,4,2,4,2,2,1,1,4,4,2,2,2,8,2,2,8,2,1,8,1,1,2,8,1,1,1,1,8,4,4,2,2,8,8,2,2,2,1,8,8,1,8,8,8,16,8,8,16,8,4,2,8,4,4,4,8,16,16,8,16,2,4,4,8,8,4,1,4,2,2,4,2,2,2,1,2,4,4,2,4,4,4,4,2,1,1,4,1,16,16,1,3,1,1,1,1,16,1,16,16,16,1,1,1,3,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,8,2,8,16,8,2,8,8,2,2,2,8,8,8,8,2,10,8,8,2,2,8,8,2,2,1,2,16,2,8,2,2,4,4,4,4,2,2,1,1,8,16,16,1,3,1,1,1,1,1,1,1,1,1,2,1,2,2,1,1,2,4,2,2,4,2,2,2,4,2,8,8,1,1,2,8,16,2,2,1,2,2,2,2,2,1,1,1,1,1,1,1,4,4,4,1,1,1,1,1,1,1,4,4,4,2,4,1,1,4,2,16,2,2,4,1,1,4,1,2,1,1,1,1,1,1,1,1,2,4,4,4,8,2,4,4,4,4,4,4,4,4,2,4,8,4,4,2,2,2,4,2,4,2,4,2,4,2,2,2,2,2,2,2,2])
theorem col694 : Tall.check dd694 (yy694.take 309) 5 plan694 := by decide +kernel
theorem blockx694w0 : Blocked dd694 yy694 5 309 := terminal smallY694 (by decide +kernel) (Tall.checkSound smallD694 _ col694)
theorem thin694 : Thin dd694 yy694 5 := finalRows smallY694 blockx694w0
theorem limit694 : Span.Limit 12 5 Fast.src694 := Span.submitDirect iso694 Quick.cover694 thin694
#print axioms limit694
def dd695 : Bucket := Quick.dd695
def yy695 : Bucket := Quick.yy695
theorem iso695 : Span.HOK 12 Fast.src695 dd695 [] := by decide +kernel
theorem smallD695 : Tall.Small dd695 := by
  have a : dd695.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY695 : Tall.Small yy695 := by
  have a : yy695.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan695 : Tall.Proof := (.done [2,2,2,16,2,16,16,16,4,2,2,2,2,2,2,2,2,2,2,2,1,1,8,8,2,2,2,1,2,2,2,16,4,1,16,8,4,4,4,2,2,2,2,2,2,2,1,1,1,1,8,4,1,1,16,1,1,1,8,8,1,1,3,1,1,8,1,1,8,8,2,8,8,8,1,8,1,1,1,4,16,2,1,3,1,2,2,2,2,2,16,4,1,2,16,16,4,1,16,1,1,4,1,1,1,1,4,4,2,3,1,4,4,4,4,1,1,16,8,8,16,8,1,16,1,8,16,1,2,4,2,16,16,2,1,1,4,1,1,1,2,2,2,2,2,1,3,1,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,2,2,1,3,2,2,2,1,1,2,1,8,8,8,1,8,8,1,2,1,3,1,1,1,1,1,8,8,1,1,2,1,1,1,1,1,1,1,1,4,8,2,8,2,2,2,16,2,2,1,2,10,2,2,2,8,2,2,2,2,2,2,2,2,2,1,8,3,1,2,1,1,1,2,2,2,1,2,1,2,2,4,2,16,8,1,2,8,2,2,2,2,2,2,2,8,8,2,2,8,8,1,8,8,1,8,1,1,8,2,1,1,2,2,16,2,2,2,2,1,3,1,2,8,2,2,1,8,1,1,1,8,8,2,2,1,2,1,1,1,16,2,2,1,8,2,2,2,1,4,2,2,2,4,1,2,8,2,8,2,1,2,2,2,8,1,16,1,1,1,1,1,1,2,2,1,1,4,2,1,1,2,2,1,1])
theorem col695 : Tall.check dd695 (yy695.take 349) 5 plan695 := by decide +kernel
theorem blockx695w0 : Blocked dd695 yy695 5 349 := terminal smallY695 (by decide +kernel) (Tall.checkSound smallD695 _ col695)
theorem thin695 : Thin dd695 yy695 5 := finalRows smallY695 blockx695w0
theorem limit695 : Span.Limit 12 5 Fast.src695 := Span.submitDirect iso695 Quick.cover695 thin695
#print axioms limit695
def dd696 : Bucket := Quick.dd696
def yy696 : Bucket := Quick.yy696
theorem iso696 : Span.HOK 12 Fast.src696 dd696 [] := by decide +kernel
theorem smallD696 : Tall.Small dd696 := by
  have a : dd696.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY696 : Tall.Small yy696 := by
  have a : yy696.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan696 : Tall.Proof := (.done [4,4,4,2,4,2,4,4,8,1,4,2,4,4,8,4,8,4,1,1,1,2,2,8,2,2,2,1,2,8,8,2,2,2,2,8,1,4,2,1,1,4,8,4,1,8,2,1,1,1,2,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,2,2,1,1,1,1,8,8,8,1,1,1,1,1,8,8,8,8,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,2,2,2,1,1,1,1,1,1,2,1,1,4,1,1,1,1,4,1,4,4,1,1,1,1,4,4,1,8,1,1,1,8,8,8,1,4,4,4,1,1,1,1,4,12,4,4,4,4,4,4,4,1,4,4,1,1,1,1,1,1,1,1,1,8,1,4,2,2,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,8,1,1,4,4,8,8,8,2,2,4,4,1,4,1,1,1,1,1,1,1,2,1,1,1,1,4,2,2])
theorem col696 : Tall.check dd696 (yy696.take 271) 5 plan696 := by decide +kernel
theorem blockx696w0 : Blocked dd696 yy696 5 271 := terminal smallY696 (by decide +kernel) (Tall.checkSound smallD696 _ col696)
theorem thin696 : Thin dd696 yy696 5 := finalRows smallY696 blockx696w0
theorem limit696 : Span.Limit 12 5 Fast.src696 := Span.submitDirect iso696 Quick.cover696 thin696
#print axioms limit696
def dd697 : Bucket := Quick.dd697
def yy697 : Bucket := Quick.yy697
theorem iso697 : Span.HOK 12 Fast.src697 dd697 [] := by decide +kernel
theorem smallD697 : Tall.Small dd697 := by
  have a : dd697.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY697 : Tall.Small yy697 := by
  have a : yy697.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan697 : Tall.Proof := (.done [2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,4,1,4,4,8,2,4,8,2,8,1,1,1,2,1,2,2,2,2,2,1,3,8,1,8,1,2,1,1,8,1,1,1,2,1,2,2,8,2,1,2,1,16,1,4,8,1,1,1,8,16,8,1,16,16,16,2,2,1,2,16,2,8,2,2,1,8,2,2,1,8,8,8,1,1,8,8,8,16,16,4,16,4,4,1,8,1,4,1,4,8,8,8,8,8,8,8,8,8,1,8,8,1,2,2,2,4,4,4,4,4,4,2,4,4,4,4,4,4,4,1,1,4,1,1,1,8,1,4,4,4,4,1,1,1,1,1,4,1,1])
theorem col697 : Tall.check dd697 (yy697.take 171) 5 plan697 := by decide +kernel
theorem blockx697w0 : Blocked dd697 yy697 5 171 := terminal smallY697 (by decide +kernel) (Tall.checkSound smallD697 _ col697)
theorem thin697 : Thin dd697 yy697 5 := finalRows smallY697 blockx697w0
theorem limit697 : Span.Limit 12 5 Fast.src697 := Span.submitDirect iso697 Quick.cover697 thin697
#print axioms limit697
def dd698 : Bucket := Quick.dd698
def yy698 : Bucket := Quick.yy698
theorem iso698 : Span.HOK 12 Fast.src698 dd698 [] := by decide +kernel
theorem smallD698 : Tall.Small dd698 := by
  have a : dd698.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY698 : Tall.Small yy698 := by
  have a : yy698.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan698 : Tall.Proof := (.done [1,1,1,1,2,2,16,4,2,2,1,1,1,4,4,4,8,4,12,8,4,8,4,8,1,8,4,2,4,1,1,2,4,4,4,8,16,4,4,4,4,8,1,4,2,1,8,2,4,8,16,4,1,1,4,8,4,8,16,4,8,4,1,4,4,4,16,4,2,4,16,8,4,4,4,4,4,4,4,4,2,2,4,4,2,4,4,4,2,4,1,4,4,4,4,8,4,2,8,2,8,4,4,16,4,2,2,2,2,8,2,2,2,2,4,16,4,16,2,1,4,4,8,2,4,4,4,4,4,16,4,4,1,1,1,1,1,1,2,2,1,1,8,8,1,16,8,1,1,8,1,8,8,8,8,8,2,8,8,2,2,2,2,2,1,16,1,8,1,1,16,8,2,2,4,1,8,2,16,16,1,16,16,16,2,2,16,8,8,2,2,2,2,2,4,16,16,2,1,2,2])
theorem col698 : Tall.check dd698 (yy698.take 201) 5 plan698 := by decide +kernel
theorem blockx698w0 : Blocked dd698 yy698 5 201 := terminal smallY698 (by decide +kernel) (Tall.checkSound smallD698 _ col698)
theorem thin698 : Thin dd698 yy698 5 := finalRows smallY698 blockx698w0
theorem limit698 : Span.Limit 12 5 Fast.src698 := Span.submitDirect iso698 Quick.cover698 thin698
#print axioms limit698
def dd699 : Bucket := Quick.dd699
def yy699 : Bucket := Quick.yy699
theorem iso699 : Span.HOK 12 Fast.src699 dd699 [] := by decide +kernel
theorem smallD699 : Tall.Small dd699 := by
  have a : dd699.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY699 : Tall.Small yy699 := by
  have a : yy699.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan699 : Tall.Proof := (.done [8,8,8,8,4,8,2,2,2,4,4,2,4,8,8,4,8,8,4,2,2,8,2,2,2,2,8,8,1,1,9,1,1,1,1,1,1,1,1,1,1,9,1,8,8,8,1,1,8,8,8,24,8,16,16,8,4,8,16,8,8,1,9,8,8,8,1,1,16,18,2,16,2,8,2,2,1,8,1,2,4,6,4,2,2,2,2,2,1,1,1,4,2,1,1,8,2,2,2,2,2,8,4,4,12,4,4,4,4,4,4,2,4,4,4,12,4,4,4,4,4,4,4,8,8,4,4,6,2,4,2,4,4,2,2,4,2,2,8,8,8,2,2,4,4,4,4,8,4,4,2,4,2,2,4,8,8,4,4,8,4,8,4,8,8,8,8,2,8,4,2,2,2,2,8,8,8,8,8,8,8,8,8,4,4,4,4,4,1,2,2,16,1,1,1,1,16,1,1,2,1,8,2,2,2,2,2,2,2,16,4,2,2,2,4,2,2,2,6,2,2,2,2,2,2,2,2,2,8,2,16,2,2,8,2,2,1,2,2,4,4,2,8,16,8,16,8,8,16,8,16,8,8,8,8,8,8,16,8,8,8,2,16,8,8,16,16,2,2,4,6,2,4,2,2,8,2,2,8,2,8,4,8,8,2,8,8,8,2,8,4,8,4,16,2,1,1,1,16,1,1,4,4,4,8,8,4,8,2,2,2,2,2,2,4,2,4,2,2,4,4,4,4,2,2,2,4,4,4,4,4,1,2,2,1,1,1,2,1,1,2,2,1,2,1,1,2,2,1,16,4,2,2,16,1,4,2,2,2,4,4,1,2,4,16,1,1,1,8,1,8,1,1,1,1,1,16,8,8,4,2,2,2,16,4,4,4,4,4,4,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,2,8,16,1,1,4,1,1,1,1,2,1])
theorem col699 : Tall.check dd699 (yy699.take 429) 5 plan699 := by decide +kernel
theorem blockx699w0 : Blocked dd699 yy699 5 429 := terminal smallY699 (by decide +kernel) (Tall.checkSound smallD699 _ col699)
theorem thin699 : Thin dd699 yy699 5 := finalRows smallY699 blockx699w0
theorem limit699 : Span.Limit 12 5 Fast.src699 := Span.submitDirect iso699 Quick.cover699 thin699
#print axioms limit699
def dd700 : Bucket := Quick.dd700
def yy700 : Bucket := Quick.yy700
theorem iso700 : Span.HOK 12 Fast.src700 dd700 [] := by decide +kernel
theorem smallD700 : Tall.Small dd700 := by
  have a : dd700.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY700 : Tall.Small yy700 := by
  have a : yy700.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan700 : Tall.Proof := (.done [2,2,2,2,2,2,2,4,2,2,1,2,2,2,2,4,1,4,1,8,1,4,1,1,1,1,2,1,4,4,4,1,2,2,1,8,2,2,2,8,4,2,2,2,2,4,4,4,1,3,2,1,1,4,1,4,4,4,1,4,1,2,8,4,1,2,2,4,4,8,1,1,2,1,3,1,1,1,2,2,2,2,8,2,8,2,2,1,2,2,2,2,4,1,1,1,1,1,2,8,8,4,4,4,4,4,5,4,4,1,1,1,4,1,4,4,2,2,1,1,4,2,8,2,2,2,2,8,2,4,8,1,4,1,2,2,2,2,4,2,1,2,8,1,8,2,4,4,1,16,2,4,8,4,8,4,2,2,8,8,8,4,2,4,1,1,8,1,1,2,1,1,1,2,4,2,1,2,8,4,1,4,4,4,1,2,4,4,1,1,1,8,4,1,1,1,4,4])
theorem col700 : Tall.check dd700 (yy700.take 198) 5 plan700 := by decide +kernel
theorem blockx700w0 : Blocked dd700 yy700 5 198 := terminal smallY700 (by decide +kernel) (Tall.checkSound smallD700 _ col700)
theorem thin700 : Thin dd700 yy700 5 := finalRows smallY700 blockx700w0
theorem limit700 : Span.Limit 12 5 Fast.src700 := Span.submitDirect iso700 Quick.cover700 thin700
#print axioms limit700
def dd701 : Bucket := Quick.dd701
def yy701 : Bucket := [125904975,84043351,84297303,125903447,1289275,3353659,67871803,68396091,68854843,68397115,3370011,11627547,11693083,18066459,26323995,26389531,34851867,43109403,43174939,45239323,59870235,78734363,85173275,93430811,93496347,101958683,110216219,110281755,126977051,101935131,78735387,110192667,45246491,110258203,112224283,85174299,101951515,59877403,126986267,93431835,110209051,118597659,125937691,93497371,110274587,126920731,126953499,101959707,110217243,110282779,126978075,126984219,10136619,12201003,126986251,67618931,70346291,86582835,3370035,18066483,85173299,85174323,84363859,17288723,18075155,18206227,26332691,26398227,26562067,27676179,59870739,85157395,78734867,93414931,94463507,93480467,26592787,26593811,26594323,59886611,60083219,126993427,126969875,126986259,126994451,78734883,26594819,85132957,101910173,118556317,85141021,126951965,59837325,126945677,126945933,67528405,84305493,84305557,85091989,85223061,84354709,85141141,85272213,203072569,101951545,19470233,1298073,3362457,34836121,34851993,101958809,101959833,27858713,27865881,204042521,59870745,25802265,27866649,78734873,12215833,126986265,182979689,27856777,27858825,27859849,10145417,12209801,3040977,86602129,84371089,85157521,85288593,86599313,26594833,101106846,211841310,113356886,19285910,3386426,204055610,203072570,3394714,34851994,36883610,101958810,101959834,27692314,45272090,126986266,10128746,135957866,144215402,12233770,12225930,11851146,45652362,45272202,16045322,202754162,101935314,13284946,3395218,2864786,3389074,3847826,85157522,26594834,27708946,12236306,16045442,12237186,12236418,126988316,9812268,3819468,45222860,27865932,26589452,70543060,26589476,3395224,27899416,45649512,12193736,12242568,204042704,42372691,9817619,26594835,25546259,25611795,26529299,26578451,60067347]
theorem iso701 : Span.HOK 12 Fast.src701 dd701 [] := by decide +kernel
theorem smallD701 : Tall.Small dd701 := by
  have a : dd701.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY701 : Tall.Small yy701 := by
  have a : yy701.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan701 : Tall.Proof := (.done [8,4,4,4,8,1,4,4,4,8,2,2,4,1,8,1,4,8,8,16,8,2,4,4,4,4,4,4,4,4,2,8,4,4,8,8,8,8,24,8,8,8,8,1,1,8,8,4,8,4,8,8,1,1,8,4,2,2,2,8,4,8,4,4,4,4,8,4,4,4,8,4,2,4,2,4,4,4,4,8,4,4,4,8,8,1,4,2,2,2,4,8,8,8,8,4,4,4,4,4,4,4,4,8,8,2,16,2,16,16,2,4,2,2,2,8,8,8,2,2,8,1,1,2,1,16,16,2,2,4,4,4,2,8,4,2,8,2,2,2,16,4,4,16,4,16,1,8,8,1,1,1,1,1,16,1,16,1,4,4,1,4,2,2,2,4,4,1,1,16,1,1,8,1,1,1,1,8,4,1,16,8,1,1,16,2])
theorem col701 : Tall.check dd701 (yy701.take 186) 5 plan701 := by decide +kernel
theorem blockx701w1 : Blocked dd701 yy701 5 186 := terminal smallY701 (by decide +kernel) (Tall.checkSound smallD701 _ col701)
def pool701 : ℕ := 0x7291c261958e130ca6709861b384c30b9c26195ce1304ae7098a1a394d852e3a00bace8805d07e40ae239a03536c30033ce980cadc9210d19b5032b72181a9334c15905e600e91f3012b7258791b01c05d5b4102eae6081e9ab040bab6120d3670906573848a26cd2403ab692019db4900aeda480679d240cab652309b469305721c81e9aa142b2cc8a15c4cc502d356281751b140baac2a44c46b5206a35a81351ad4791a81a159660d069a3468c279134613c49a119664d084f32680679934c1aa43a614d21d00ceb0e824c8f2c6c1b056650388f181b127832b9c22529669128ab348944d9a44a0ecd225297191017336882e93a241359d121a91b890d48bc486a43e255d018d2791a81905d330c92c598643526c32189b6191c8c70cb0a5c46435266321a91719309e44c984f126442799322138e99019a74c804f3a642522f32613a83960d521c94549a54a264d2a507269528a334a94499a54a0ccd2a5066655203336a9e442a34f22131a3910b8d3c8910e944c9874e220d3a613069d289834e8657380c962cc46791c8133c8d4099e45a04cf238826394cc131c8e6098657304c32b9426195c6132c933099685984cb22cc264b16613289b3098e46384c34c9c261954e130c967098647384c22b9c26113ce13083e709941d294ca275066513a433089d61980cdb0cca524c664316633203e4399e46a02c174585609aac2b3c8d00d9e46206cd259036691c81b309e40d9e44a06cf215036692a81b2c9540d9e06a06ce235036691a81b2c8d40d9e46a06c7235036613a81b289d40d9ac1a06cd24d0362b2681b348b40d92c5a06cc26d036791841b349620d9a47106cc278836592a41b2c8d20d944e906c962c8363918c1b159260d8a4b306c5239836213cc1b0c9560d8646b06c22758360b26c1b058b60d80cdb06c827507641aa43b209d21d902e90ec0665876013ac3b3c0912b9419195ca04ccae781284f
def bias701 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped701 : pool701 = values yy701 := by decide +kernel
theorem total701 : bias701 = high yy701 := by decide +kernel
theorem count701 : 194=yy701.length := by decide +kernel
def chartx701w0 : Bins := [labels 10 0xb900b000af00ae00aa009b0087007b00710069,labels 15 0xa500900082006f006e0068006700650062005d005b005a005900580057,labels 5 0x8c008b008400800072]
theorem inspectx701w0 : compactInspect dd701 pool701 bias701 194 8687123 194 2 186 5 chartx701w0 := by decide +kernel
theorem blockx701w0 : Blocked dd701 yy701 5 194 := singleStep smallD701 smallY701 shaped701 total701 count701 inspectx701w0 blockx701w1
theorem thin701 : Thin dd701 yy701 5 := finalRows smallY701 blockx701w0
def omit701 : Bucket := []
def perm701 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,186,62,63,64,187,188,65,189,66,190,67,191,68,69,192,70,193,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185]
theorem choice701 : Span.exactList Quick.yy701 omit701 yy701 perm701 := by decide +kernel
theorem limit701 : Span.Limit 12 5 Fast.src701 := by
  apply Span.submit iso701 Quick.cover701 smallY701 choice701 thin701
  simp [omit701]
#print axioms limit701
def dd702 : Bucket := Quick.dd702
def yy702 : Bucket := Quick.yy702
theorem iso702 : Span.HOK 12 Fast.src702 dd702 [] := by decide +kernel
theorem smallD702 : Tall.Small dd702 := by
  have a : dd702.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY702 : Tall.Small yy702 := by
  have a : yy702.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan702 : Tall.Proof := (.done [8,8,8,8,2,2,2,1,4,2,1,1,1,1,1,8,8,8,8,8,1,1,2,3,1,2,2,1,8,2,2,1,1,2,2,8,1,4,2,8,1,1,8,1,8,1,1,1,1,1,1,1,1,1,1,1,1,4,2,8,1,2,1,1,1,1,1,1,1,1,8,4,4,4,4,4,4,4,4,4,2,2,2,1,2,4,2,2,2,2,4,2,2,2,2,1,1,4,4,4,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,8,1,2,2,2,1,1,2,1,1,1,1,4,4,4,2,8,1,8,1,2,2,8,8,8,2,2,16,2,2,4,1,4,2,2,2,8,4,1,4,1,2,2,2,2,2,2,2,2,8,2,8,2,2,8,2,2,2,2,1,8,1,8,2,4,2,2,4,4,4,4,8,4,2,4])
theorem col702 : Tall.check dd702 (yy702.take 192) 5 plan702 := by decide +kernel
theorem blockx702w0 : Blocked dd702 yy702 5 192 := terminal smallY702 (by decide +kernel) (Tall.checkSound smallD702 _ col702)
theorem thin702 : Thin dd702 yy702 5 := finalRows smallY702 blockx702w0
theorem limit702 : Span.Limit 12 5 Fast.src702 := Span.submitDirect iso702 Quick.cover702 thin702
#print axioms limit702
def dd703 : Bucket := Quick.dd703
def yy703 : Bucket := Quick.yy703
theorem iso703 : Span.HOK 12 Fast.src703 dd703 [] := by decide +kernel
theorem smallD703 : Tall.Small dd703 := by
  have a : dd703.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY703 : Tall.Small yy703 := by
  have a : yy703.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan703 : Tall.Proof := (.done [2,1,4,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,8,4,1,1,1,4,8,4,8,8,8,8,8,4,8,4,8,4,4,1,1,4,8,4,1,1,1,1,8,1,1,2,2,1,2,1,1,1,2,2,1,2,4,1,1,2,1,1,1,8,8,4,2,8,4,1,2,2,1,2,2,8,2,8,1,4,8,4,4,2,4,4,4,4,1])
theorem col703 : Tall.check dd703 (yy703.take 95) 5 plan703 := by decide +kernel
theorem blockx703w0 : Blocked dd703 yy703 5 95 := terminal smallY703 (by decide +kernel) (Tall.checkSound smallD703 _ col703)
theorem thin703 : Thin dd703 yy703 5 := finalRows smallY703 blockx703w0
theorem limit703 : Span.Limit 12 5 Fast.src703 := Span.submitDirect iso703 Quick.cover703 thin703
#print axioms limit703
end Ribbon
