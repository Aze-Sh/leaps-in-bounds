import Simples
import FamilyLists
import ScreenGroup108
import ScreenGroup109
import ScreenGroup110
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd869 : Bucket := Quick.dd869
def yy869 : Bucket := Quick.yy869
theorem iso869 : Span.HOK 12 Fast.src869 dd869 [] := by decide +kernel
theorem smallD869 : Tall.Small dd869 := by
  have a : dd869.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY869 : Tall.Small yy869 := by
  have a : yy869.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan869 : Tall.Proof := (.done [1,1,2,2,2,2,4,2,1,2,4,4,1,1,1,1,2,1,2,4,2,2,2,2,1,4,4,4,4,8,4,8,8,4,1,1,1,3,1,1,1,1,1,1,1,1,2,6,4,2,2,4,2,2,18,16,2,2,2,2,2,2,2,4,4,2,16,1,1,1,1,1,1,1,2,1,1,1,1,1,1,8,1,1,4,1,1,2,1,1,2,8,2,2,2,1,16,16,1,1,1,1,1,1,16,1,1,2,2,2,6,4,2,2,2,2,2,2,3,1,2,2,1,1,2,2,2,1,1,1,2,2,2,16,4,2,1,2,8,3,1,1,1,1,1,1,1,3,8,1,1,1,1,1,3,8,6,4,1,8,8,2,1,3,1,2,1,2,1,2,1,1,2,1,2,1,1,4,1,1,2,1,2,1,1,2,1,1,1,1,1,1,2,1,1,1,1,2,8,2,2,2,16,2,2,2,2,2,8,1,4,1,8,1,1,8,8,1,8,8,1,1,4,1,1,4,8,4,4,1,4,4,16,8,4,1,8,8,1,16,1,1,4,1,1,1,8,1,4,8,12,4,8,4,4,1,1,8,8,16,16,4,1,8,8,1,2,1,4,1,8,8,8,1,1,1,1,2,1,16,1,2,1,1,2,1,2,1,2,1,1,1,1,8,1,8,8,1,4,1,1,16,1,2,1,1,16,16,4,1,1,1,2,1,1,1,1,16,1,1,1,8,8,1,1,4,4,2,2,2,2,2,2,2,2,4,2,8,2,16,4,8,2,2,2,8,1,2,2,8,16,2,2,6,4,2,2,2,2,2,2,2,2,8,2,2,1,2,4,2,1,2,1,4,16,8,2,1])
theorem col869 : Tall.check dd869 (yy869.take 378) 5 plan869 := by decide +kernel
theorem blockx869w0 : Blocked dd869 yy869 5 378 := terminal smallY869 (by decide +kernel) (Tall.checkSound smallD869 _ col869)
theorem thin869 : Thin dd869 yy869 5 := finalRows smallY869 blockx869w0
theorem limit869 : Span.Limit 12 5 Fast.src869 := Span.submitDirect iso869 Quick.cover869 thin869
#print axioms limit869
def dd870 : Bucket := Quick.dd870
def yy870 : Bucket := Quick.yy870
theorem iso870 : Span.HOK 12 Fast.src870 dd870 [] := by decide +kernel
theorem smallD870 : Tall.Small dd870 := by
  have a : dd870.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY870 : Tall.Small yy870 := by
  have a : yy870.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan870 : Tall.Proof := (.done [2,1,4,8,1,1,1,1,1,1,2,1,4,2,4,8,1,1,1,2,1,2,1,3,1,1,1,1,3,1,1,1,9,1,1,1,1,3,1,1,1,1,2,4,2,2,1,2,1,3,1,2,1,2,1,1,2,8,1,2,1,1,1,1,1,1,1,1,1,1,1,1,4,2,4,4,4,4,8,4,4,2,8,8,1,1,1,1,1,4,8,4,1,1,2,4,1,8,4,1,1,1,1,8,8,2,2,8,4,8,8,8,4,4,4,4,4,4,8,8,4,1,1,2,2,1,1,1,1,1,4,4,2,4,2,2,18,2,2,2,2,1,2,2,2,2,2,1,2,2,4,4,2,2,2,2,2,2,2,2,1,4,6,2,2,2,2,2,2,2,2,4,2,2,1,1,2,2,2,4,2,2,2,4,4,4,2,2,2,4,2,1,4,2,2,2,2,2,2,1,1,1,1,8,2,1,2,2,2,4,2,2,2,2,4,4,4,4,4,1,4,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,8,8,8,1,2,3,2,1,1,1,1,1,1,2,1,1,1,1,1,2,2,2,2,2,4,1,4,2,4,2,2,4,2,2,2,2,4,2])
theorem col870 : Tall.check dd870 (yy870.take 276) 5 plan870 := by decide +kernel
theorem blockx870w0 : Blocked dd870 yy870 5 276 := terminal smallY870 (by decide +kernel) (Tall.checkSound smallD870 _ col870)
theorem thin870 : Thin dd870 yy870 5 := finalRows smallY870 blockx870w0
theorem limit870 : Span.Limit 12 5 Fast.src870 := Span.submitDirect iso870 Quick.cover870 thin870
#print axioms limit870
def dd871 : Bucket := Quick.dd871
def yy871 : Bucket := Quick.yy871
theorem iso871 : Span.HOK 12 Fast.src871 dd871 [] := by decide +kernel
theorem smallD871 : Tall.Small dd871 := by
  have a : dd871.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY871 : Tall.Small yy871 := by
  have a : yy871.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan871 : Tall.Proof := (.done [2,2,2,6,2,2,2,1,3,2,2,2,1,1,2,2,2,4,5,1,8,1,1,1,1,1,1,1,1,2,6,2,2,2,2,2,2,2,1,2,2,4,2,1,4,2,1,4,8,1,1,1,1,4,1,2,2,2,2,2,2,2,1,2,2,2,2,4,2,2,2,1,3,4,2,2,1,1,2,4,4,4,4,1,1,1,4,2,4,2,1,8,2,2,4,4,4,4,4,4,8,4,4,2,2,2,2,4,4,4,4,4,4,1,1,1,8,1,1,2,1,1,1,1,1,1,1,1,1,2,4,8,8,1,2,8,1,8,4,2,8,1,4,4,8,8,8,1,2,1,1,4,4,4,4,4,4,4,4,4,2,2,1,1,1,2,2,4,2,1,3,1,1,1,1,1,2,1,1,1,1,2,2,1,1,1,1,2,2,2,1,2,8,2,2,2,1,1,4,2,2,4,2,1,1,2,4,4,1,4,4,4,4,2,4,4,8,8,8,1,4,1,4,4,4,4,4,1,1,1,2,4,4,4,4,4,4])
theorem col871 : Tall.check dd871 (yy871.take 237) 5 plan871 := by decide +kernel
theorem blockx871w0 : Blocked dd871 yy871 5 237 := terminal smallY871 (by decide +kernel) (Tall.checkSound smallD871 _ col871)
theorem thin871 : Thin dd871 yy871 5 := finalRows smallY871 blockx871w0
theorem limit871 : Span.Limit 12 5 Fast.src871 := Span.submitDirect iso871 Quick.cover871 thin871
#print axioms limit871
def dd872 : Bucket := Quick.dd872
def yy872 : Bucket := Quick.yy872
theorem iso872 : Span.HOK 12 Fast.src872 dd872 [] := by decide +kernel
theorem smallD872 : Tall.Small dd872 := by
  have a : dd872.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY872 : Tall.Small yy872 := by
  have a : yy872.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan872 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,4,16,16,8,1,2,1,1,16,16,4,16,4,4,4,4,1,1,1,4,1,1,1,1,16,1,3,1,2,1,1,1,2,1,1,16,1,1,2,4,1,1,1,1,8,8,8,4,8,8,8,16,4,4,4,12,4,1,4,4,4,4,1,4,4,4,4,4,16,8,4,4,4,4,4,4,8,4,4,4,8,8,4,8,8,4,4,4,4,4,4,4,4,4,4,1,4,4,4,2,8,8,4,1,4,4,2,2,8,16,2,16,4,16,4,1,1,1,2,1,1,1,1,1,2,1,1,2,4,8,1,1,4,4,8,8,8,4,8,2,6,6,2,6,2,2,2,2,8,8,8,2,2,2,2,2,2,8,4,4,8,4,2,6,2,2,2,2,2,2,2,2,2,2,2,16,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,8,2,6,4,2,4,2,2,8,8,8,2,2,2,2,8,2,8,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,2,2,2,2,2,4,4,2,2,2,2,2,2,1,9,1,1,8,8,8,8,1,1,1,1,8,4,8,1,1,1,2,1,1,1,1,1,1,1,2,1,2,8,4,4,1,2,4,4,12,4,4,8,2,4,2,1,4,2,4,4,4,1,4,8,2,1,4,4,8,8,8,2,2,2,8,4,8,2,2,4,4,4,4,2,8,4])
theorem col872 : Tall.check dd872 (yy872.take 324) 5 plan872 := by decide +kernel
theorem blockx872w0 : Blocked dd872 yy872 5 324 := terminal smallY872 (by decide +kernel) (Tall.checkSound smallD872 _ col872)
theorem thin872 : Thin dd872 yy872 5 := finalRows smallY872 blockx872w0
theorem limit872 : Span.Limit 12 5 Fast.src872 := Span.submitDirect iso872 Quick.cover872 thin872
#print axioms limit872
def dd873 : Bucket := Quick.dd873
def yy873 : Bucket := Quick.yy873
theorem iso873 : Span.HOK 12 Fast.src873 dd873 [] := by decide +kernel
theorem smallD873 : Tall.Small dd873 := by
  have a : dd873.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY873 : Tall.Small yy873 := by
  have a : yy873.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan873 : Tall.Proof := (.done [8,2,10,2,8,8,8,2,2,8,8,8,2,8,2,2,8,8,2,8,8,1,1,1,1,4,4,4,1,1,1,1,1,2,8,1,1,1,3,1,1,1,8,8,8,8,1,8,8,8,1,2,1,8,1,8,2,8,1,1,8,1,1,8,2,8,1,2,1,8,8,8,8,1,1,1,1,1,4,1,1,8,4,1,1,1,8,16,8,4,4,2,2,2,2,2,4,2,2,2,2,2,2,2,2,4,4,1,4,4,8,1,1,4,2,2,2,8,1,2,2,2,16,2,2,2,4,4,4,4,4,4,1,8,1,1,1,1,8])
theorem col873 : Tall.check dd873 (yy873.take 139) 5 plan873 := by decide +kernel
theorem blockx873w0 : Blocked dd873 yy873 5 139 := terminal smallY873 (by decide +kernel) (Tall.checkSound smallD873 _ col873)
theorem thin873 : Thin dd873 yy873 5 := finalRows smallY873 blockx873w0
theorem limit873 : Span.Limit 12 5 Fast.src873 := Span.submitDirect iso873 Quick.cover873 thin873
#print axioms limit873
def dd874 : Bucket := Quick.dd874
def yy874 : Bucket := Quick.yy874
theorem iso874 : Span.HOK 12 Fast.src874 dd874 [] := by decide +kernel
theorem smallD874 : Tall.Small dd874 := by
  have a : dd874.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY874 : Tall.Small yy874 := by
  have a : yy874.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan874 : Tall.Proof := (.done [8,2,2,2,8,2,2,1,5,1,1,4,1,2,6,2,2,2,2,8,1,3,1,2,1,4,1,2,1,4,8,2,2,2,1,8,2,2,2,2,2,1,3,1,2,2,10,2,2,2,2,18,2,2,16,2,1,2,2,2,2,2,2,8,2,2,2,2,1,3,2,8,2,2,2,2,1,2,2,1,1,1,4,1,2,2,2,2,1,1,1,2,1,2,1,2,1,2,1,1,4,2,1,4,4,1,4,1,2,2,2,1,1,1,2,2,2,8,2,2,16,1,2,2,2,2,1,2,4,16,16,4,4,1,2,1,1,1,8,8,2,2,16,2,2,2,1,2,2,8,16,2,8,16,8,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,4,1,2,1,8,1,4,2,2,1,2,10,8,2,2,2,8,2,8,2,8,2,1,1,1,2,1,2,1,2,1,8,1,8,2,1,3,1,2,2,8,2,2,2,16,1,1,1,2,16,1,1,1,1,4,2,1,1,2,1,2,1,1,1,1,1,1,1,8,2,2,4,1,2,1,4,8,8,8,4,8,4,4,2,2,2,2,2,2,4,2,2,1,2,2,2,2,16,1,2,2,1,2,4,4,2,16,2,2,8,2,2,4,4,8,8,8,8,16,2,1,1,1,1,1])
theorem col874 : Tall.check dd874 (yy874.take 296) 5 plan874 := by decide +kernel
theorem blockx874w0 : Blocked dd874 yy874 5 296 := terminal smallY874 (by decide +kernel) (Tall.checkSound smallD874 _ col874)
theorem thin874 : Thin dd874 yy874 5 := finalRows smallY874 blockx874w0
theorem limit874 : Span.Limit 12 5 Fast.src874 := Span.submitDirect iso874 Quick.cover874 thin874
#print axioms limit874
def dd875 : Bucket := Quick.dd875
def yy875 : Bucket := Quick.yy875
theorem iso875 : Span.HOK 12 Fast.src875 dd875 [] := by decide +kernel
theorem smallD875 : Tall.Small dd875 := by
  have a : dd875.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY875 : Tall.Small yy875 := by
  have a : yy875.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan875 : Tall.Proof := (.done [1,2,4,1,1,1,1,1,1,2,2,2,2,2,2,1,1,2,2,2,2,2,1,2,2,8,1,8,1,1,1,1,16,1,8,2,2,1,1,1,2,1,1,8,2,1,2,2,2,2,1,1,2,2,1,3,1,2,2,2,2,1,2,1,4,6,2,2,2,2,2,2,2,16,2,2,2,2,2,2,2,2,8,1,1,2,2,2,16,1,2,2,2,16,2,2,1,1,4,2,4,12,4,8,4,4,4,4,4,1,4,4,1,2,8,4,4,2,2,4,1,1,1,1,8,1,1,2,2,2,1,2,1,2,2,2,4,4,1,4,1,1,1,4,4,4,4,4,1,8,1,2,4,16,2,2,4,4,8,8,4,4,4,1,8,8,8,8,8,1,4,1,2,2,4,4,4])
theorem col875 : Tall.check dd875 (yy875.take 177) 5 plan875 := by decide +kernel
theorem blockx875w0 : Blocked dd875 yy875 5 177 := terminal smallY875 (by decide +kernel) (Tall.checkSound smallD875 _ col875)
theorem thin875 : Thin dd875 yy875 5 := finalRows smallY875 blockx875w0
theorem limit875 : Span.Limit 12 5 Fast.src875 := Span.submitDirect iso875 Quick.cover875 thin875
#print axioms limit875
def dd876 : Bucket := Quick.dd876
def yy876 : Bucket := Quick.yy876
theorem iso876 : Span.HOK 12 Fast.src876 dd876 [] := by decide +kernel
theorem smallD876 : Tall.Small dd876 := by
  have a : dd876.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY876 : Tall.Small yy876 := by
  have a : yy876.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan876 : Tall.Proof := (.done [1,4,4,4,4,1,1,4,4,4,4,2,2,4,1,4,2,4,4,4,1,2,3,2,2,1,8,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,2,2,1,1,1,1,1,8,2,3,2,1,8,8,2,1,2,1,2,4,2,1,2,2,2,4,2,2,1,2,2,8,1,4,1,1,3,1,1,1,1,1,2,2,4,1,2,1,1,2,2,8,2,1,1,8,8,8,8,8,4,4,2,4,2,1,1,1,1,2,1,2,1,1,8,8,2,2,2,2,2,1,1,4,1,1,1,2,4,4,2,1,8,8,8,2,1,1,2,1,1,2,2,2,2,1,1,1,2,2,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,8,4,4,4,1,4,2,1,1,1,2,2,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,2,2,1,2,1,1,2,1,2,4,2,8,8,1,8,1,1,1,1,1,1,1,1,1,2,8,8,2,1,2,2,2,2,2,2])
theorem col876 : Tall.check dd876 (yy876.take 261) 5 plan876 := by decide +kernel
theorem blockx876w0 : Blocked dd876 yy876 5 261 := terminal smallY876 (by decide +kernel) (Tall.checkSound smallD876 _ col876)
theorem thin876 : Thin dd876 yy876 5 := finalRows smallY876 blockx876w0
theorem limit876 : Span.Limit 12 5 Fast.src876 := Span.submitDirect iso876 Quick.cover876 thin876
#print axioms limit876
def dd877 : Bucket := Quick.dd877
def yy877 : Bucket := Quick.yy877
theorem iso877 : Span.HOK 12 Fast.src877 dd877 [] := by decide +kernel
theorem smallD877 : Tall.Small dd877 := by
  have a : dd877.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY877 : Tall.Small yy877 := by
  have a : yy877.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan877 : Tall.Proof := (.done [1,1,3,1,1,1,1,2,16,1,8,2,1,1,8,1,8,8,1,1,8,1,8,8,8,8,1,8,8,8,1,1,1,1,4,16,1,8,8,1,1,8,2,2,10,2,2,2,2,2,2,2,8,1,2,1,1,2,2,2,2,1,8,2,8,8,8,4,4,2,8,1,2,2,2,16,2,2,4,16,16,1,1,8,1,1,1,2,2,1,2,1,1,1,16,1,1,1,2,2,1,1,1,1,1,4,4,16,16,16,16,4,4,1,2,2,2,2,2,2,2,2,2,2,4,2,2,2,4,2,16,2,16,4,1,1,1,1,2,1,1,1,1,2,1,1,1,1,4,2,2,2,4,2,2,4,2,4,4,2,2,1,4,4,16,2,1,1,1,1,16,1,1,1,2,1,1,1,1,1,1,1,1,16,16,8,16,4,4,1,4,4,4,1,2,1,2,2,4,2,2,4,4,4,4,4,4,4,4,2,2,2,2,4,4,2,2])
theorem col877 : Tall.check dd877 (yy877.take 217) 5 plan877 := by decide +kernel
theorem blockx877w0 : Blocked dd877 yy877 5 217 := terminal smallY877 (by decide +kernel) (Tall.checkSound smallD877 _ col877)
theorem thin877 : Thin dd877 yy877 5 := finalRows smallY877 blockx877w0
theorem limit877 : Span.Limit 12 5 Fast.src877 := Span.submitDirect iso877 Quick.cover877 thin877
#print axioms limit877
def dd878 : Bucket := Quick.dd878
def yy878 : Bucket := [52191,205605199,29657431,96733527,96764247,96536923,96510299,96543067,96544859,4410779,8605083,75582875,12733851,79842715,75648411,79826331,6493595,136517019,138614171,73471387,203494811,205591963,73536923,203560347,205657499,12797339,138626459,142820763,209798555,209864091,134437275,12798363,142821787,209799579,209865115,138629531,79842459,138631323,77743899,205600027,23160091,27354395,29451547,96560411,92366107,94397723,96544027,27477275,153306395,159597851,94455067,94520603,159811867,94462235,96772379,92456475,94520859,204624411,90256411,90268699,94463003,96560155,155531291,90271771,12799371,79777163,79842699,205600139,79783307,138631563,79785099,96560395,94553611,111151059,111216083,88171859,96544083,90260819,96772435,79842707,142825875,177424531,90268947,94463251,96560403,106185021,71846749,140002205,169362333,173032349,155731357,206326045,206652717,152650189,152651149,96748853,6052181,88655445,26283493,72437093,96537957,152651205,4398521,12783033,25365945,29429177,88149433,92343737,79826361,92409273,96472505,58918329,96535993,113378745,96537017,50564281,58920121,96537785,113380537,12799289,79777081,79842617,96537913,73479481,29451577,96560441,79783225,88171833,92366137,96494905,90252601,94446905,96544057,96552249,5599545,72446265,72642873,74723641,108269881,13984057,26566969,29712697,96559417,96756025,26583353,43237689,58966329,26591545,51757369,59883833,79785017,96545849,58952761,90256441,96560185,51753017,108277817,51495385,85049817,101827033,72446297,96575833,74076761,12799385,79842713,137041305,204019097,74061209,204084633,206181785,25904537,160122265,143345049,151733657,159597977,159991193,96552345,206194073,160056729,160105881,138631577,206197145,160121241,177422745,160122009,74073881,204027161,90268953,94463257,96560409,160122137,139352345,74739993,85041641,72446313,96538025,205600169,206644649,160507305,96544169,177407401,96545961,206648617,96560425,204027273,96560521,160122249,12787121,96538033,29713713,96560433,96757041,13988145,14004561,160122257,88629598,69880414,74074206,138840478,206194974,88170862,108277814,96772438,139366806,168726934,172396950,143467462,12783034,79760826,79826362,6495546,12799290,79777082,79842618,27462970,90246458,94440762,96537914,94506298,6501690,12805434,25388346,29451578,96560442,92366138,92431674,27469114,94512442,96552250,96559418,6503482,19086394,23149626,12807226,79785018,79850554,27470906,90254394,94448698,96545850,94514234,90256442,96560186,77663194,69815130,25897562,12799386,79777178,79842714,137041306,204019098,74061210,204084634,206181786,143345050,206194074,206197146,2844442,11233050,9135898,10708762,11101978,11167514,11216666,11224858,11225882,11232026,11226394,74075418,137049370,74069274,204092698,206189850,11232538,25912602,27485466,96560410,74081562,94528794,160113946,160122138,137058586,74084634,11232794,25912858,27485722,2849306,11233818,11234330,74083354,138622378,137049482,74069386,204092810,206189962,11233034,96560434,9665074,27474994,111216594,11233042,11237906,11974178,71978300,88630588,74074716,152642988,96757044,13969316,13985572,13985668,96538040,74069304,25912632,96560440,160122264,11233048,206189992,160114088,155486495,138500507,138566043,138627483,138631451,73545018,79783226,88171834,79848762,96494906,96544058,205600170,205665706,96560426,4398491,4413851,138631579,138615195,12802451,138631571,4398522,6495642,138631578,12787122,96538041,79760825,79777177,96538009,12799387,12668315,79777179,12783003,79760795,12799131,79776923,12799259,96537883,79784987,96545819,96537939,96545875,12787091,12799379,79777171,29703187,73479451,203502875,90268955,94463259,77686043,86074651,90252571,94446875,73479563,203502987,90268939,94463243,73479482,90252602,94446906,204027162,90268954,94463258,204027274,88129887,88170843,90259803,71388571,71454107,79711643,79775131,205604251,79840667,205669787,79776155,205605275,79841691,205670811,205607323,205672859,79777051,79842587,73491739,79783195,88171803,90203419,96494875,90260763,96552219,73494811,90267931,96559387]
theorem iso878 : Span.HOK 12 Fast.src878 dd878 [] := by decide +kernel
theorem smallD878 : Tall.Small dd878 := by
  have a : dd878.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY878 : Tall.Small yy878 := by
  have a : yy878.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan878 : Tall.Proof := (.done [1,1,4,4,4,4,2,4,8,1,1,1,1,9,1,1,1,16,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,2,8,2,6,2,2,2,8,8,16,2,8,1,2,2,1,8,1,2,2,2,2,1,8,1,1,1,4,1,1,4,16,8,2,2,4,2,2,2,1,1,16,2,2,2,2,1,1,1,4,1,1,4,4,4,2,4,2,4,4,4,4,16,8,8,16,16,16,16,1,16,16,16,16,16,16,8,16,16,8,8,16,16,2,2,18,2,16,2,2,2,2,2,16,4,16,2,2,2,4,4,4,2,2,4,16,16,4,16,16,2,2,16,2,2,4,2,4,4,4,4,2,2,1,1,8,1,1,1,1,16,17,16,1,16,1,16,1,1,16,1,1,16,16,1,8,2,8,2,16,16,1,2,4,4,16,16,16,16,2,16,16,16,2,16,16,16,16,16,2,2,2,4,2,1,1,8,8,1,1,4,2,2,1,1,1,4,8,8,16,8,2,2,2,8,2,8,8,8,8,2,16,2,6,16,2,16,2,2,2,8,8,8,2,2,2,8,2,8,8,2,2,2,8,8,8,1,1,1,8,1,1,1,1,16,1,1,8,24,8,8,8,8,8,8,8,8,8,8,8,8,1,1,8,16,8,4,2,2,16,16,1,2,8,8,8,8,8,8,2,16,8,1,1,1,8,2,8,8,8,8,8,2,1,4,8,16,2,4,4,4,16,2,16,2,16,8,2,16])
theorem col878 : Tall.check dd878 (yy878.take 339) 5 plan878 := by decide +kernel
theorem blockx878w7 : Blocked dd878 yy878 5 339 := terminal smallY878 (by decide +kernel) (Tall.checkSound smallD878 _ col878)
def pool878 : ℕ := 0x1705846cac2c236461711b2e0a28d9585146cb80ca36560651b2a0b28d9305946c8c2ca364c24d1b260a68db109466d882a336c42499b26124cdb105266c9829336c42459b26122cdb105166c9828b364c04d9b22126cd9105366cac282b6541615b2a060afb0a4d628b42ca34561651a6149a8d168494e8ac24a74461353a2d0b2859585942d8426b16461358b2d0928d9584946ca42ca364a1651b2d0b28d9585946d8426a36461351b0e29e099305364c1869b260c31d932e096299704354cb8258364c16c1b2e0868d830d346c98299360c34c9b26086cd830c366c9829b360c14d9b061a6cd970436649829b324c10db92e086dc830c76c9086b3340631d9a0218edd210d664c186b326843199b421accd810d666c0863b365c1652a6211ad53104d6a8b824a745c0653a261329d150594e8982ca74462353a421ac8da10d266d084b336841599b4a2448fa62c96a18946b500ab67184c5a2cc170594e0316ca7046a35382e086dc03559e101aace480d527a42e2329a246496b08d494b8548653c225269e02dad888156f4240ab671235083e9068cf0c8126f4645c16532055b3853128d6298546b1446a358a4159ac5210cd6a88d4d8340ab6c1a055b50d00ade868346cc3418b661a055b30d11a9c469056b23498b451a4c5928d168994688d4ca345c1651a0d1b28d062d9468156ca34c4a351a6151a8d11a8d4690566a3446a4d1a055a68d02ad8c6815696340ab471a055938d02a99c68152ce340a3671a045b38d02ad9c68056ce34c4a519a62522cd222d16698942b34c2a159a2350acd30a456690562b344c24d9a260a6cd030d366831654b44294b5a25085ed170590e8ac268745a22c3a2e0961d1684b0e8ac258741a32c3a261361d1305b0e8186d8741613c3a0919e1d018cf0e8b82c2745c1453a2d1129d068c94e8b04ca74581653a2e0b29d070594e8306ca740c3653a0319a9d168834e8b821a745a10d3a2b0869d068c34e89849a744c14d3a061a69d018c74e89841b744c10dba06186dd22348f1948d232ca0e919642748cb17128558ce8606c541616e625248f211a26788d490bc42a4a5e2a430af262d16441ab62a20d571312e23298970594c438aca625c10db10618ed8a62d1624b82cb12c2935892e0b294b144d4a4b825952a9305a92e092d4a64496a58a24b52c4135a92e086d49145c5a4a2343d247471194272c8ca62d1464b82ca325a165192b0b28cb0a4d4648d48e3298b4499549a0cca62d0665894a33284359994c582cca62916658948b325c145994c4a2cca60d16652168b3288b45994c5a2cc862d16658942b32c2a15992350accb0a456650562b324c24d99061a6cc91a94964b8342b24517159308e0ec9447076462383b2674303918ad81c970590e4ac268723838c392e0961c9305b0e47238272315c1390cae09c8e0f04e45278272195a1392e2309c970584e438ac272195613906ab09c99d044e48e862724547139228b89c8155c4e4b828a725c125392d0929c958494e4b80ca7258165392a0b29c930594e4b82ca721c165392309a9c970434e49849a724c14d39061a69c9b0832e4b8219723830cb9181c65c970426e4d840b725c105b91c182dc970036e4b041b724c20db92c086dc950436e43821b721830db906186dc810c76e52328b8a5c10d65228a6b286443794a918caa05c59552e2229aa4651635232839ac51452d626248ea52116754a0873aa18439d42c21ce91212d74ca8827a5c165132d0b2899585944d5269126883599326126c99712854cac28aa65c125532a0b2a99a84174cd400fa65a2c60b2e0b2859305b22d086b3164c1658b6209ac59309362c9829b160c34d8b2b0b80da514e06cb82c8365a1641b2b0b20d9584d06d864a4365a2461b2c1630d9712846cb42c236986891b2d1228d9685146d3068a36923451b0d1a28d9704946cb40ca36581651b2e0b28d8705946c342ca36161651b6209a8d92891c6d086b1364c24c9b421a8cdb209266d9029336883499b061a4cda00d666d9048b36c81459b441a2cda10d166c1868b36c42159b6110acd9188566d8822b36c21159b2308acda10c566d0462b36063159b26106cd9209366c9849b360c24d9b240a6cd820d366c0869b365c1285b2e090ad9702856cb8212b65c481572e204ab8712255d882929e000cbdf
def bias878 : ℕ := 0x3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffff3ffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped878 : pool878 = values yy878 := by decide +kernel
theorem total878 : bias878 = high yy878 := by decide +kernel
theorem count878 : 431=yy878.length := by decide +kernel
def chartx878w6 : Bins := [labels 21 0x1510150014e014d014c014a01490147014400dd00d500d400d300d200d100bc009f008300800061005f,labels 13 0x152014801420141013d013b0139013701310130012f00e200c8,labels 21 0x14600d600ce00cc00c600c100aa009e009d009b009500940093009200910090008c006f0065005e005d,labels 1 0x13e]
theorem inspectx878w6 : compactInspect dd878 pool878 bias878 431 138414363 344 1 339 5 chartx878w6 := by decide +kernel
theorem blockx878w6 : Blocked dd878 yy878 5 344 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w6 blockx878w7
def chartx878w5 : Bins := [labels 21 0x13d00e000d600cf00b800b600af00ad00ab00aa009f009d009b00950094009300920091009000200000,labels 20 0x14f00e200ce00be00b700b300b200ae00ac00ab00a5009e008c00650062005e005d005a00340022,labels 14 0x1420141013e01330132012d011e011d010900d8005100500039001e,labels 17 0x1450108010700d500bf00b500b400a300a200610060005b00590058005700560021]
theorem inspectx878w5 : compactInspect dd878 pool878 bias878 431 71312682 353 1 344 5 chartx878w5 := by decide +kernel
theorem blockx878w5 : Blocked dd878 yy878 5 353 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w5 blockx878w6
def chartx878w4 : Bins := [labels 17 0x1470145014400d80065006400630061005f005e005d005c00580056004800380037,labels 17 0x1490146010400d300cb00c900c600c1009c009b009a009900970096008f00810055,labels 2 0x62005b]
theorem inspectx878w4 : compactInspect dd878 pool878 bias878 431 4397458 363 2 353 5 chartx878w4 := by decide +kernel
theorem blockx878w4 : Blocked dd878 yy878 5 363 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w4 blockx878w5
def chartx878w3 : Bins := [labels 6 0x141013d00e200e000dd00d7,labels 2 0x142012e]
theorem inspectx878w3 : compactInspect dd878 pool878 bias878 431 79760793 367 2 363 5 chartx878w3 := by decide +kernel
theorem blockx878w3 : Blocked dd878 yy878 5 367 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w3 blockx878w4
def chartx878w2 : Bins := [labels 17 0x1520146014400e200ce00cc00c800c600c100b200650062005e005d005a00580057,labels 20 0x1510145012e011400e100e000df00dd00db00da00d900d800d700a700610060005b005900560055,labels 18 0x14c013a01390138015f00c000bf00b900b500b100a900a800a2009c008a008900880039]
theorem inspectx878w2 : compactInspect dd878 pool878 bias878 431 12651539 384 2 367 5 chartx878w2 := by decide +kernel
theorem blockx878w2 : Blocked dd878 yy878 5 384 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w2 blockx878w3
def chartx878w1 : Bins := [labels 24 0x145011400e100e000dd00da00d900d8009f009c008a00610060005b0059005800570056005501550004000300020153,labels 27 0x13d00d500d400b800b700b600b4009e009d009b0098009500940093009200910090008d008c008b0086007600750074007300720051,labels 12 0xdf00db00bf00b500b200a2005d005a0039003400220000]
theorem inspectx878w1 : compactInspect dd878 pool878 bias878 431 69281034 403 2 384 5 chartx878w1 := by decide +kernel
theorem blockx878w1 : Blocked dd878 yy878 5 403 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w1 blockx878w2
def chartx878w0 : Bins := [labels 42 0x152014d014b014600d600cf00ce00cc00c800c600c100be00b800b700b600b300b200af00ae00ad00ac00ab00aa00a5009d009b0098009500940093009200910090008c00740073006f00680062005e005d0058,labels 14 0x1510150014f014a0149014801390192013700e200d500ab00650064,labels 10 0x14c01420141013e013d01040102010000fb00dd,labels 1 0x109]
theorem inspectx878w0 : compactInspect dd878 pool878 bias878 431 71319835 431 1 403 5 chartx878w0 := by decide +kernel
theorem blockx878w0 : Blocked dd878 yy878 5 431 := singleStep smallD878 smallY878 shaped878 total878 count878 inspectx878w0 blockx878w1
theorem thin878 : Thin dd878 yy878 5 := finalRows smallY878 blockx878w0
def omit878 : Bucket := []
def perm878 : Bucket := [0,403,339,1,2,3,4,5,404,6,7,405,8,353,9,367,10,368,369,406,11,12,13,407,14,408,370,371,15,16,17,18,19,20,21,22,23,24,25,26,27,409,410,28,411,412,29,354,355,30,340,341,356,31,342,32,413,414,33,415,416,34,35,417,418,372,373,36,37,38,374,419,420,375,384,385,39,40,386,421,41,387,388,389,42,43,422,423,44,424,45,425,390,391,46,47,48,49,426,50,427,51,343,52,428,429,53,430,54,55,56,57,376,377,58,59,60,61,62,63,64,65,66,392,393,67,68,69,70,394,395,71,72,73,74,378,75,76,77,78,379,380,381,382,79,357,358,80,81,82,83,84,383,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,363,364,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,365,164,366,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,359,227,228,229,230,231,232,233,234,235,236,237,238,239,396,344,240,241,242,243,345,346,244,347,245,348,246,397,398,349,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,360,266,267,268,269,270,271,272,273,274,275,361,276,277,278,279,280,281,282,283,284,285,286,287,288,289,399,290,291,292,293,294,295,400,401,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,350,351,352,311,402,312,313,314,315,362,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338]
theorem choice878 : Span.exactList Quick.yy878 omit878 yy878 perm878 := by decide +kernel
theorem limit878 : Span.Limit 12 5 Fast.src878 := by
  apply Span.submit iso878 Quick.cover878 smallY878 choice878 thin878
  simp [omit878]
#print axioms limit878
def dd879 : Bucket := Quick.dd879
def yy879 : Bucket := Quick.yy879
theorem iso879 : Span.HOK 12 Fast.src879 dd879 [] := by decide +kernel
theorem smallD879 : Tall.Small dd879 := by
  have a : dd879.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY879 : Tall.Small yy879 := by
  have a : yy879.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan879 : Tall.Proof := (.done [8,8,1,1,3,1,1,2,8,1,8,1,1,1,3,1,1,1,1,1,1,1,1,8,8,8,1,1,1,1,2,8,1,1,1,1,8,1,1,1,8,8,8,8,8,8,8,8,8,1,8,1,8,8,1,1,1,1,1,1,1,1,8,1,3,1,1,1,8,1,8,8,1,1,1,1,1,2,2,16,2,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,4,2,2,1,1,1,1,1,16,8,1,1,1,16,1,2,2,2,2,8,8,8,1,8,16,1,2,1,2,1,2,2,2,2,2,1,16,4,4,4,8,8,4,4,4,2,4,4,4,2,2,1,4,1,2,8,8,8,16,2,16,2,2,1,8,8,8,8,1,2,16,16,8,16,1,8,2,8,2,4,4,4,16,4,4,4,1,2,2,16,16,2,4,4,2])
theorem col879 : Tall.check dd879 (yy879.take 191) 5 plan879 := by decide +kernel
theorem blockx879w0 : Blocked dd879 yy879 5 191 := terminal smallY879 (by decide +kernel) (Tall.checkSound smallD879 _ col879)
theorem thin879 : Thin dd879 yy879 5 := finalRows smallY879 blockx879w0
theorem limit879 : Span.Limit 12 5 Fast.src879 := Span.submitDirect iso879 Quick.cover879 thin879
#print axioms limit879
def dd880 : Bucket := Quick.dd880
def yy880 : Bucket := [170919823,69421239,72511543,206712887,206721079,203573655,69888151,204089495,204097687,206709527,8613031,75705511,10701991,77794471,9659559,43213991,34825383,42165415,43082919,43148455,43197607,101917863,109257895,43205799,42166439,109275303,75720871,100886695,109144231,109209767,109258919,77809831,109267111,111298727,43212967,101933223,109273255,209853735,43144487,143807783,176313639,177231143,177345831,177361191,209861671,177361959,43213863,109275175,101343687,201993607,136990087,204082567,35284359,169485703,101345671,204097927,177284743,9137287,10710151,11168903,77802631,204090503,43213959,77817991,109275271,111306887,177350407,209861895,13857287,86051515,58857259,177342251,77809843,13791795,96612915,54747747,43213987,109275299,177362211,70371501,101957805,107135149,169493805,137448333,168905613,170937229,137645453,204573325,138169613,34818485,101927349,68372917,100878773,101796277,101861813,101910965,101925301,35285173,101345461,101869749,69454005,101927093,107135157,101927221,137448341,168905621,170937237,204540821,68577685,101083541,101869973,101927317,70601109,204556693,103172501,204753301,70150293,101607573,103180437,1789349,101927333,1797285,9137317,9661605,43213989,43215013,101935269,109275301,177362213,34499013,101607877,68053445,101083589,101345733,101476805,101591493,101599685,101605829,101607621,101607749,1797509,1928581,1994117,138169733,101935493,101607813,11889797,11431045,111569029,5486341,13842181,13874693,34687929,51448761,51463097,70600889,40030393,73814201,103174329,107106489,54771897,107135161,168905529,3492761,137448345,168905625,137644953,170150809,170937241,34849641,43205481,43237993,44455081,111547561,96867497,111562921,177294121,77929161,109386441,111418057,101927345,111548593,42887345,101607601,109471921,111560881,111562929,43207473,177294129,177359665,111569041,85275585,101607873,101949614,103163086,168437582,169486094,6539446,69454006,73582774,84304342,156844694,3042454,70134934,204090518,204221590,70150294,43213990,109275302,177362214,34497990,101590470,101605830,101607814,11431046,111569030,153358234,75906226,9860274,11431058,169486156,74202188,204225612,206322764,101927348,206715956,101083604,101607636,156307348,156831380,101607876,156831620,6739128,177362215,168973607,177358119,169493895,177362183]
theorem iso880 : Span.HOK 12 Fast.src880 dd880 [] := by decide +kernel
theorem smallD880 : Tall.Small dd880 := by
  have a : dd880.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY880 : Tall.Small yy880 := by
  have a : yy880.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan880 : Tall.Proof := (.done [1,2,2,16,2,8,4,4,8,16,2,2,2,2,2,6,2,2,2,2,2,2,2,2,2,10,2,2,2,8,2,2,2,8,2,2,2,4,2,2,2,2,2,2,4,2,4,16,8,4,1,4,4,4,4,8,4,4,4,4,4,4,4,8,8,8,4,4,2,1,1,1,2,2,2,1,2,2,2,16,16,8,4,1,1,1,4,16,4,1,9,8,1,1,8,1,16,2,4,2,8,8,8,16,16,16,16,16,8,8,4,8,8,16,8,8,4,4,8,8,8,2,2,2,2,2,2,2,2,4,12,4,8,4,4,4,8,8,4,4,4,4,2,4,4,4,4,4,8,4,4,2,1,1,1,16,2,8,8,2,1,8,1,1,1,1,8,1,1,2,2,2,2,8,2,8,1,1,1,1,1,8,4,4,8,8,8,16,1,1,8,16,4,2,4,4,4,2,2,8,8,16,8,8,4,8,8,2,2,2,4,4,8,8,8,8,1,8,2,8,4,4,4,4,8,4,8,8,1,1,8,1,2])
theorem col880 : Tall.check dd880 (yy880.take 233) 5 plan880 := by decide +kernel
theorem blockx880w1 : Blocked dd880 yy880 5 233 := terminal smallY880 (by decide +kernel) (Tall.checkSound smallD880 _ col880)
def pool880 : ℕ := 0x1524aa0ea1a45875492293a849549d524aa4e066d4b84ac87c21839a7112b21d289510f94307346a1819a7518a4786861349b46261e2630b0f1308d87898a1a274c05736490259d2c890c79649240f9a353344302b9b218c1cd30c60e61c630712e308399719524aa4c68368a6149b25310b9a259858592cc2a2c96217164b00b9b2592b2852c50661d6231645b108f22d80c7916ca1a270e50513a718989338c27415c60e69c128a99e09a99a2455249662a914b31149a5989a9942c4d4c916268668b130734588a39a2c4d4c316261349b13520d649a146b2494a3592a914b293532854971852a4d4c29522a654a9149e1348a4d0da442786d2a304b9951225cca0d12e6542297328314b9901aa5cca8452ce4cc58172343c0b9331285c989942e48cca172262d0b921aa45c8c450ee462217722114bb9069db02834cdc140a76e0a6a66885057364282d5b214c1cd30a613698541e26c28079b61403adb0a01b6d8530734a29839a314c1cc38a60e49c530714e29831a714c14d38a60669c520734e29839a71441cd38aa925525341b452984da294526d14a29364a5049b652822db294036d94a61349a500da6d29899a254c1cd12a42e689561a24ca98992655862932a4354995309a4ca9849a654c0cd32a416699561885caa8c12e55422972a8314b95309a49a998b02d4c26916a423c8b5309345a9829a2d4434d16a61341b530984da984926d4c22936a60349b5209a4da984d26d4426936a83c4d0d618c546a0d13635460971aa114b8d418a5c6a86914b4cc5815a613c0ad218e456aa49548cd06d14629364a31a1b1319708c8cc1a4e4664a348b354903958e085caca4215760d372076411e83aa489c1cd44d10e6836887251b4438a4d921d854590e4a32c870553643828db21c116d90ea91268761524c39829a61d4344b0e21a658761506c3a0a9361d8145b0e60a61c7341b4138a4d909d524a84ec823c275492893aa48549d520aa4ea8255274492a938a49549d9043a4e68360a7309b0538a4d829cd44914e68348a7251a4539a0ca29cd04d14e68168a7301b453920da29cd06d14e28368a7149a2539a0c929cc26494e29324a714932538a45929c506c94e21364a7149b253824d929c946194e0a34ca72419653820db29d8a4462ec2a4897615144b90a9a25d844932ec525037629181b9149c0dc846916ea30078f
def bias880 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffff3ffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped880 : pool880 = values yy880 := by decide +kernel
theorem total880 : bias880 = high yy880 := by decide +kernel
theorem count880 : 238=yy880.length := by decide +kernel
def chartx880w0 : Bins := [labels 33 0xe500e300e200cd00cb00c000b700b600b300a3009b0091008a0088008700860085008300820081007f0076007500740072006d006600640062005c0057004f0045,labels 21 0xe800df00de00dd00d900bf00be00b800b500b200b100af00ae009f009e009d0094008900840082004a,labels 8 0xe600ba00b900a100a0009c008b0051]
theorem inspectx880w0 : compactInspect dd880 pool880 bias880 238 168969479 238 2 233 5 chartx880w0 := by decide +kernel
theorem blockx880w0 : Blocked dd880 yy880 5 238 := singleStep smallD880 smallY880 shaped880 total880 count880 inspectx880w0 blockx880w1
theorem thin880 : Thin dd880 yy880 5 := finalRows smallY880 blockx880w0
def omit880 : Bucket := []
def perm880 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,233,39,234,40,41,42,235,43,44,45,46,47,48,49,50,51,52,53,236,54,55,56,57,58,59,60,61,62,63,64,65,66,67,237,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232]
theorem choice880 : Span.exactList Quick.yy880 omit880 yy880 perm880 := by decide +kernel
theorem limit880 : Span.Limit 12 5 Fast.src880 := by
  apply Span.submit iso880 Quick.cover880 smallY880 choice880 thin880
  simp [omit880]
#print axioms limit880
end Ribbon
