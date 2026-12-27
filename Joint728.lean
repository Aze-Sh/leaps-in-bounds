import Simples
import FamilyLists
import ScreenGroup91
import ScreenGroup92
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd728 : Bucket := Quick.dd728
def yy728 : Bucket := Quick.yy728
theorem iso728 : Span.HOK 12 Fast.src728 dd728 [] := by decide +kernel
theorem smallD728 : Tall.Small dd728 := by
  have a : dd728.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY728 : Tall.Small yy728 := by
  have a : yy728.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan728 : Tall.Proof := (.done [2,2,2,2,2,6,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,1,2,2,2,2,2,1,3,2,2,1,2,1,1,1,1,2,2,2,2,1,1,1,1,2,4,2,1,1,1,1,2,1,1,1,2,2,1,1,1,2,1,4,2,4,4,4,4,4,4,4,1,4,1,4,2,1,4,1,2,2,2])
theorem col728 : Tall.check dd728 (yy728.take 94) 5 plan728 := by decide +kernel
theorem blockx728w0 : Blocked dd728 yy728 5 94 := terminal smallY728 (by decide +kernel) (Tall.checkSound smallD728 _ col728)
theorem thin728 : Thin dd728 yy728 5 := finalRows smallY728 blockx728w0
theorem limit728 : Span.Limit 12 5 Fast.src728 := Span.submitDirect iso728 Quick.cover728 thin728
#print axioms limit728
def dd729 : Bucket := Quick.dd729
def yy729 : Bucket := Quick.yy729
theorem iso729 : Span.HOK 12 Fast.src729 dd729 [] := by decide +kernel
theorem smallD729 : Tall.Small dd729 := by
  have a : dd729.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY729 : Tall.Small yy729 := by
  have a : yy729.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan729 : Tall.Proof := (.done [2,1,1,2,1,1,1,1,1,2,2,4,2,2,4,2,2,4,4,1,1,4,2,2,1,1,1,2,8,1,1,2,1,1,4,1,1,4,1,8,4,4,4,4,4,4,4,4,2,2,4,4,4,1,4,4,4,4,2,1,2,1,1,1,1,1,1,1,2,1,1,1,1,2,1,8,1,4,4,4,1,1])
theorem col729 : Tall.check dd729 (yy729.take 82) 5 plan729 := by decide +kernel
theorem blockx729w0 : Blocked dd729 yy729 5 82 := terminal smallY729 (by decide +kernel) (Tall.checkSound smallD729 _ col729)
theorem thin729 : Thin dd729 yy729 5 := finalRows smallY729 blockx729w0
theorem limit729 : Span.Limit 12 5 Fast.src729 := Span.submitDirect iso729 Quick.cover729 thin729
#print axioms limit729
def dd730 : Bucket := Quick.dd730
def yy730 : Bucket := Quick.yy730
theorem iso730 : Span.HOK 12 Fast.src730 dd730 [] := by decide +kernel
theorem smallD730 : Tall.Small dd730 := by
  have a : dd730.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY730 : Tall.Small yy730 := by
  have a : yy730.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan730 : Tall.Proof := (.done [4,4,2,4,4,4,2,4,2,4,4,1,2,2,1,4,2,2,1,2,2,6,2,2,2,2,2,2,2,2,2,4,4,2,2,2,2,2,2,2,1,1,1,2,2,4,1,4,4,4,4,4,12,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,2,4,2,2,2,4,4,1,2,1,4,4,2,4,1,1,8,4,12,4,4,4,4,4,4,4,4,4,2,2,1,1,4,4,4,1,4,4,8,2,2,2,8,16,16,16,16,8,16,8,2,16,4,2,4,8,16,2,1,2,1,16,2,2,8,4,4,4,8,4,2,2,2,4,1,2,1,1,3,1,1,1,1,1,1,1,2,1,2,4,4,4,12,4,12,4,4,4,4,4,4,12,4,4,4,4,4,6,2,2,2,2,4,4,2,2,4,4,4,4,4,8,8,16,8,8,8,8,4,4,4,4,2,2,1,8,4,4,8,2,2,4,1,1,1,1,2,1,1,2,1,1,2,2,2,1,1,1,8,8,8,8,8,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,1,8,2,4,12,4,2,4,4,4,4,4,2,4,4,2,4,2,4,4,4,4,8,8,8,8,4,4,4,4,4,2,4,8,16,1,1,1,2,8,8,8,4,4,8,4])
theorem col730 : Tall.check dd730 (yy730.take 294) 5 plan730 := by decide +kernel
theorem blockx730w0 : Blocked dd730 yy730 5 294 := terminal smallY730 (by decide +kernel) (Tall.checkSound smallD730 _ col730)
theorem thin730 : Thin dd730 yy730 5 := finalRows smallY730 blockx730w0
theorem limit730 : Span.Limit 12 5 Fast.src730 := Span.submitDirect iso730 Quick.cover730 thin730
#print axioms limit730
def dd731 : Bucket := Quick.dd731
def yy731 : Bucket := Quick.yy731
theorem iso731 : Span.HOK 12 Fast.src731 dd731 [] := by decide +kernel
theorem smallD731 : Tall.Small dd731 := by
  have a : dd731.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY731 : Tall.Small yy731 := by
  have a : yy731.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan731 : Tall.Proof := (.done [2,2,2,2,2,4,2,8,4,8,8,2,4,1,4,2,1,4,4,8,1,3,1,1,1,8,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,2,8,1,2,2,4,2,4,3,2,2,2,1,4,4,4,8,4,4,4,4,4,1,4,4,4,2,1,1,2,2,8,2,2,2,1,1,1,1,1,1,1,4,1,1,2,1,1,1,1,1,2,1,1,4,1,4,1,8,8,8,4,8,1,1,1,1,1,1])
theorem col731 : Tall.check dd731 (yy731.take 112) 5 plan731 := by decide +kernel
theorem blockx731w0 : Blocked dd731 yy731 5 112 := terminal smallY731 (by decide +kernel) (Tall.checkSound smallD731 _ col731)
theorem thin731 : Thin dd731 yy731 5 := finalRows smallY731 blockx731w0
theorem limit731 : Span.Limit 12 5 Fast.src731 := Span.submitDirect iso731 Quick.cover731 thin731
#print axioms limit731
def dd732 : Bucket := Quick.dd732
def yy732 : Bucket := Quick.yy732
theorem iso732 : Span.HOK 12 Fast.src732 dd732 [] := by decide +kernel
theorem smallD732 : Tall.Small dd732 := by
  have a : dd732.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY732 : Tall.Small yy732 := by
  have a : yy732.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan732 : Tall.Proof := (.done [4,4,4,4,4,4,4,2,2,2,4,4,1,4,4,4,4,4,8,1,8,2,2,2,8,8,4,4,2,2,2,2,1,4,4,1,1,1,1,4,1,1,2,8,1,2,2,1,2,1,2,1,8,1,1,1,8,2,2,2,2,8,1,8,2,2,2,2,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1])
theorem col732 : Tall.check dd732 (yy732.take 91) 5 plan732 := by decide +kernel
theorem blockx732w0 : Blocked dd732 yy732 5 91 := terminal smallY732 (by decide +kernel) (Tall.checkSound smallD732 _ col732)
theorem thin732 : Thin dd732 yy732 5 := finalRows smallY732 blockx732w0
theorem limit732 : Span.Limit 12 5 Fast.src732 := Span.submitDirect iso732 Quick.cover732 thin732
#print axioms limit732
def dd733 : Bucket := Quick.dd733
def yy733 : Bucket := Quick.yy733
theorem iso733 : Span.HOK 12 Fast.src733 dd733 [] := by decide +kernel
theorem smallD733 : Tall.Small dd733 := by
  have a : dd733.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY733 : Tall.Small yy733 := by
  have a : yy733.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan733 : Tall.Proof := (.done [2,2,1,1,4,8,4,4,4,4,4,8,4,4,2,8,8,2,2,1,1,1,1,1,2,1,1,1,4,1,3,1,1,2,1,2,1,1,1,1,2,1,2,2,2,1,1,1,1,1,2,1,1,1,8,4,8,4,2,8,2,4,8,2,1,2,4,2,8,8,2,2,2,4,8,2,2,2,4,2,2,1,3,2,1,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,1,1,1,4,2,4,1,1,1,4,4,4,4,1,1,1,4,1,1,2,1,2,2,2,2,2,2,2,1,4,1,8,1,2,1,2])
theorem col733 : Tall.check dd733 (yy733.take 136) 5 plan733 := by decide +kernel
theorem blockx733w0 : Blocked dd733 yy733 5 136 := terminal smallY733 (by decide +kernel) (Tall.checkSound smallD733 _ col733)
theorem thin733 : Thin dd733 yy733 5 := finalRows smallY733 blockx733w0
theorem limit733 : Span.Limit 12 5 Fast.src733 := Span.submitDirect iso733 Quick.cover733 thin733
#print axioms limit733
def dd734 : Bucket := Quick.dd734
def yy734 : Bucket := Quick.yy734
theorem iso734 : Span.HOK 12 Fast.src734 dd734 [] := by decide +kernel
theorem smallD734 : Tall.Small dd734 := by
  have a : dd734.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY734 : Tall.Small yy734 := by
  have a : yy734.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan734 : Tall.Proof := (.done [4,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,2,4,2,4,8,2,2,2,4,2,4,2,1,8,8,8,8,2,4,4,1,2,8,8,4,8,1,8,4,2,2,4,2,2,4,2,2,2,2,4,1,2,1,1,2,2,2,2,2,2,2,1])
theorem col734 : Tall.check dd734 (yy734.take 73) 5 plan734 := by decide +kernel
theorem blockx734w0 : Blocked dd734 yy734 5 73 := terminal smallY734 (by decide +kernel) (Tall.checkSound smallD734 _ col734)
theorem thin734 : Thin dd734 yy734 5 := finalRows smallY734 blockx734w0
theorem limit734 : Span.Limit 12 5 Fast.src734 := Span.submitDirect iso734 Quick.cover734 thin734
#print axioms limit734
def dd735 : Bucket := Quick.dd735
def yy735 : Bucket := Quick.yy735
theorem iso735 : Span.HOK 12 Fast.src735 dd735 [] := by decide +kernel
theorem smallD735 : Tall.Small dd735 := by
  have a : dd735.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY735 : Tall.Small yy735 := by
  have a : yy735.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan735 : Tall.Proof := (.done [2,1,2,2,1,1,2,2,2,1,1,1,1,1,2,1,1,2,3,1,2,2,1,2,1,1,1,2,1,2,1,1,2,1,1,2,2,1,2,1,1,1,4,1,1,2,2,3,1,1,1,1,2,2,2,1,1,1,1,2,2,2,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1])
theorem col735 : Tall.check dd735 (yy735.take 88) 5 plan735 := by decide +kernel
theorem blockx735w0 : Blocked dd735 yy735 5 88 := terminal smallY735 (by decide +kernel) (Tall.checkSound smallD735 _ col735)
theorem thin735 : Thin dd735 yy735 5 := finalRows smallY735 blockx735w0
theorem limit735 : Span.Limit 12 5 Fast.src735 := Span.submitDirect iso735 Quick.cover735 thin735
#print axioms limit735
def dd736 : Bucket := Quick.dd736
def yy736 : Bucket := Quick.yy736
theorem iso736 : Span.HOK 12 Fast.src736 dd736 [] := by decide +kernel
theorem smallD736 : Tall.Small dd736 := by
  have a : dd736.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY736 : Tall.Small yy736 := by
  have a : yy736.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan736 : Tall.Proof := (.done [2,1,2,2,4,4,1,1,1,1,1,2,1,2,1,1,2,1,2,2,2,2,4,4,2,4,2,1,2,2,2,1,2,2,1,2,2,1,2,2,4,2,1,1,2,1,2,4,1,1,4,1,2,4,4,4,4,4,4,4,2,4,1,1,2,1,4,1,2,2,2,2,2,2,2,2,4,4,1,1,4,1,2,2,4,1,4,1,4,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1])
theorem col736 : Tall.check dd736 (yy736.take 104) 5 plan736 := by decide +kernel
theorem blockx736w0 : Blocked dd736 yy736 5 104 := terminal smallY736 (by decide +kernel) (Tall.checkSound smallD736 _ col736)
theorem thin736 : Thin dd736 yy736 5 := finalRows smallY736 blockx736w0
theorem limit736 : Span.Limit 12 5 Fast.src736 := Span.submitDirect iso736 Quick.cover736 thin736
#print axioms limit736
def dd737 : Bucket := Quick.dd737
def yy737 : Bucket := Quick.yy737
theorem iso737 : Span.HOK 12 Fast.src737 dd737 [] := by decide +kernel
theorem smallD737 : Tall.Small dd737 := by
  have a : dd737.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY737 : Tall.Small yy737 := by
  have a : yy737.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan737 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,4,1,1,2,8,2,2,1,1,2,2,2,2,1,1,3,2,2,2,1,2,2,2,1,2,2,2,1,1,1,1,1,1,2,2,2,1,2,1,2,2,4,1,4,2,2,4,4,4,8,4,4,2,1,2])
theorem col737 : Tall.check dd737 (yy737.take 79) 5 plan737 := by decide +kernel
theorem blockx737w0 : Blocked dd737 yy737 5 79 := terminal smallY737 (by decide +kernel) (Tall.checkSound smallD737 _ col737)
theorem thin737 : Thin dd737 yy737 5 := finalRows smallY737 blockx737w0
theorem limit737 : Span.Limit 12 5 Fast.src737 := Span.submitDirect iso737 Quick.cover737 thin737
#print axioms limit737
def dd738 : Bucket := Quick.dd738
def yy738 : Bucket := Quick.yy738
theorem iso738 : Span.HOK 12 Fast.src738 dd738 [] := by decide +kernel
theorem smallD738 : Tall.Small dd738 := by
  have a : dd738.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY738 : Tall.Small yy738 := by
  have a : yy738.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan738 : Tall.Proof := (.done [1,1,2,1,4,4,1,1,2,1,1,1,4,1,2,2,2,2,1,1,1,1,3,2,2,2,1,1,1,2,1,1,2,1,2,2,2,2,2,2,2,4,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,6,2,2,2,2,2,1,2,1,2,1,2,2,2,2,2,2,4,2,2,2,2,2,1,2,1,2,1,1,2,1,2,1,4,4,4,4,2,2,4,4,2,2,4,1,1,1,1,2,2,2,2,2,2,2])
theorem col738 : Tall.check dd738 (yy738.take 112) 5 plan738 := by decide +kernel
theorem blockx738w0 : Blocked dd738 yy738 5 112 := terminal smallY738 (by decide +kernel) (Tall.checkSound smallD738 _ col738)
theorem thin738 : Thin dd738 yy738 5 := finalRows smallY738 blockx738w0
theorem limit738 : Span.Limit 12 5 Fast.src738 := Span.submitDirect iso738 Quick.cover738 thin738
#print axioms limit738
def dd739 : Bucket := Quick.dd739
def yy739 : Bucket := Quick.yy739
theorem iso739 : Span.HOK 12 Fast.src739 dd739 [] := by decide +kernel
theorem smallD739 : Tall.Small dd739 := by
  have a : dd739.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY739 : Tall.Small yy739 := by
  have a : yy739.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan739 : Tall.Proof := (.done [2,2,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,2,2,1,2,4,2,2,2,2,2,2,4,2,2,2,2,4,2,2,1,1,1,1,1,1,2,1,2,1,1,1,2,2,2,2,2,2,2,1,4,4,4,4,4,2,1,4,4,4,2,2,2])
theorem col739 : Tall.check dd739 (yy739.take 73) 5 plan739 := by decide +kernel
theorem blockx739w0 : Blocked dd739 yy739 5 73 := terminal smallY739 (by decide +kernel) (Tall.checkSound smallD739 _ col739)
theorem thin739 : Thin dd739 yy739 5 := finalRows smallY739 blockx739w0
theorem limit739 : Span.Limit 12 5 Fast.src739 := Span.submitDirect iso739 Quick.cover739 thin739
#print axioms limit739
end Ribbon
