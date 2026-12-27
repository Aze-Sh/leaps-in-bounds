import Simples
import FamilyLists
import ScreenGroup32
import ScreenGroup33
import ScreenGroup34
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd261 : Bucket := Quick.dd261
def yy261 : Bucket := Quick.yy261
theorem iso261 : Span.HOK 12 Fast.src261 dd261 [] := by decide +kernel
theorem smallD261 : Tall.Small dd261 := by
  have a : dd261.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY261 : Tall.Small yy261 := by
  have a : yy261.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan261 : Tall.Proof := (.done [1,16,8,16,8,4,1,16,1,16,16,1,1,4,16,2,2,8,1,16,16,16,16,1,16,1,8,1,8,1,4,1,1,1,4,16,1,2,16,2,2,2,2,16,4,16,1,2,1,1,2,1,1,16,1,1,1,1,1,1,1,8,1,1,16,1,1,1,16,4,2,3,1,2,1,1,1,1,1,1,3,1,1,1,1,3,2,1,2,1,3,2,1,1,1,2,1,1,2,1,1,1,1,1,2,2,2,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,2,6,2,2,2,2,2,4,2,2,1,3,2,8,1,2,2,2,2,2,18,2,2,16,16,2,1,2,2,2,2,1,2,2,2,2,2,8,2,1,2,2,1,2,2,1,16,2,2,4,16,1,1,1,1,1,1,1,3,2,2,1,2,1,1,2,1,1,1,4,1,4,4,4,1,1,16,2,1,1,4,1,16,16,2,1,1,2,8,8,8,2,1,1,4,4,4,4,16,4,2,8,16,1,1,4,1,1,1,4,4,4,1,1,1,8,4,2,2,4,4,4,4,1,2,16,16,16,8,2,2,2,16,8,1,1,4,4,4,1,2,1,8,8,4,2,1,1,2,2,2,1,4,1,1,2,2,4,8,4,4,1,2,2,1,1,2,1,2,2,2,2,2,1,1,2,1,1,2,2,2,2,2,2,2,1,4])
theorem col261 : Tall.check dd261 (yy261.take 312) 5 plan261 := by decide +kernel
theorem blockx261w0 : Blocked dd261 yy261 5 312 := terminal smallY261 (by decide +kernel) (Tall.checkSound smallD261 _ col261)
theorem thin261 : Thin dd261 yy261 5 := finalRows smallY261 blockx261w0
theorem limit261 : Span.Limit 12 5 Fast.src261 := Span.submitDirect iso261 Quick.cover261 thin261
#print axioms limit261
def dd262 : Bucket := Quick.dd262
def yy262 : Bucket := Quick.yy262
theorem iso262 : Span.HOK 12 Fast.src262 dd262 [] := by decide +kernel
theorem smallD262 : Tall.Small dd262 := by
  have a : dd262.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY262 : Tall.Small yy262 := by
  have a : yy262.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan262 : Tall.Proof := (.done [1,8,1,1,1,3,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,2,16,1,16,1,1,1,1,2,2,1,2,1,1,4,1,4,1,1,8,2,1,1,1,1,9,1,1,1,1,4,12,4,4,8,4,8,1,8,8,16,8,1,4,1,16,16,1,16,4,1,1,1,2,1,1,1,4,1,4,8,1,1,4,4,4,4,4,2,4,2,1,8,1,1,4,4,8,8,1,8,1,1,4,8,4,2,4,2,16,4,4,16,16,2,2,2,8,2,2,2,2,16,2,2,1,1,16,8,2,1,2,2,2,2,2,16,8,8,8,8,4,16,16,8,16,16,4,16,4,8,8,4,8])
theorem col262 : Tall.check dd262 (yy262.take 159) 5 plan262 := by decide +kernel
theorem blockx262w0 : Blocked dd262 yy262 5 159 := terminal smallY262 (by decide +kernel) (Tall.checkSound smallD262 _ col262)
theorem thin262 : Thin dd262 yy262 5 := finalRows smallY262 blockx262w0
theorem limit262 : Span.Limit 12 5 Fast.src262 := Span.submitDirect iso262 Quick.cover262 thin262
#print axioms limit262
def dd263 : Bucket := Quick.dd263
def yy263 : Bucket := Quick.yy263
theorem iso263 : Span.HOK 12 Fast.src263 dd263 [] := by decide +kernel
theorem smallD263 : Tall.Small dd263 := by
  have a : dd263.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY263 : Tall.Small yy263 := by
  have a : yy263.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan263 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,4,1,1,1,1,1,16,1,1,8,1,1,4,2,2,1,2,2,2,2,4,1,8,8,1,2,2,2,2,2,2,16,8,2,2,2,2,2,2,2,1,8,16,8,1,4,1,1,1,1,2,2,2,1,2,2,8,8,8,4,8,2,2,8,4,8,8,2,2,2,2,2,2,2,2,2,1,4,2,2,2,2,2,8,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,16,16,8,8,2,16,16,1,8,4,4,4,4,4])
theorem col263 : Tall.check dd263 (yy263.take 179) 5 plan263 := by decide +kernel
theorem blockx263w0 : Blocked dd263 yy263 5 179 := terminal smallY263 (by decide +kernel) (Tall.checkSound smallD263 _ col263)
theorem thin263 : Thin dd263 yy263 5 := finalRows smallY263 blockx263w0
theorem limit263 : Span.Limit 12 5 Fast.src263 := Span.submitDirect iso263 Quick.cover263 thin263
#print axioms limit263
def dd264 : Bucket := Quick.dd264
def yy264 : Bucket := Quick.yy264
theorem iso264 : Span.HOK 12 Fast.src264 dd264 [] := by decide +kernel
theorem smallD264 : Tall.Small dd264 := by
  have a : dd264.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY264 : Tall.Small yy264 := by
  have a : yy264.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan264 : Tall.Proof := (.done [2,2,8,2,8,8,2,2,4,4,4,4,4,4,4,4,8,8,16,8,2,2,2,8,1,8,2,4,4,4,8,2,2,2,2,2,2,16,8,2,2,2,2,2,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,1,4,1,8,4,4,4,4,2,1,8,4,4,4,4,4,4,2,8,8,1,8,4,4,4,4,4,4,16,16,8,16,16,1,1,1,3,1,1,8,8,2,2,8,2,1,1,8,2,4,8,4,1,16,8,8,2,8,8,16,2,2,8,2,2,8,8,8,8,1,1,3,1,1,1,1,2,1,1,2,8,2,8,1,1,8,8,8,4,1,8,2,2,4,4,1,4,4,4,4,4,4,4,4,16,1,2,2,4,4,4,4,1,1,1,1,1,2,8,16,1,1,1,1,1,1,8,2,16])
theorem col264 : Tall.check dd264 (yy264.take 199) 5 plan264 := by decide +kernel
theorem blockx264w0 : Blocked dd264 yy264 5 199 := terminal smallY264 (by decide +kernel) (Tall.checkSound smallD264 _ col264)
theorem thin264 : Thin dd264 yy264 5 := finalRows smallY264 blockx264w0
theorem limit264 : Span.Limit 12 5 Fast.src264 := Span.submitDirect iso264 Quick.cover264 thin264
#print axioms limit264
def dd265 : Bucket := Quick.dd265
def yy265 : Bucket := Quick.yy265
theorem iso265 : Span.HOK 12 Fast.src265 dd265 [] := by decide +kernel
theorem smallD265 : Tall.Small dd265 := by
  have a : dd265.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY265 : Tall.Small yy265 := by
  have a : yy265.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan265 : Tall.Proof := (.done [4,1,1,1,1,4,4,8,2,1,1,2,1,8,4,1,1,4,2,8,4,8,4,8,8,2,4,2,2,2,8,4,2,2,2,2,4,4,4,4,1,2,2,8,2,2,4,2,1,1,4,8,2,8,2,2,2,2,2,2,4,2,1,1,1,1,2,4,1,2,1,1,1,4,1,1,1,1,1,8,8,8,4,4,4,4,2,2,8,1,2,2,2,4,8,8,1,2,2,2,2,2])
theorem col265 : Tall.check dd265 (yy265.take 102) 5 plan265 := by decide +kernel
theorem blockx265w0 : Blocked dd265 yy265 5 102 := terminal smallY265 (by decide +kernel) (Tall.checkSound smallD265 _ col265)
theorem thin265 : Thin dd265 yy265 5 := finalRows smallY265 blockx265w0
theorem limit265 : Span.Limit 12 5 Fast.src265 := Span.submitDirect iso265 Quick.cover265 thin265
#print axioms limit265
def dd266 : Bucket := Quick.dd266
def yy266 : Bucket := Quick.yy266
theorem iso266 : Span.HOK 12 Fast.src266 dd266 [] := by decide +kernel
theorem smallD266 : Tall.Small dd266 := by
  have a : dd266.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY266 : Tall.Small yy266 := by
  have a : yy266.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan266 : Tall.Proof := (.done [2,2,4,4,1,2,2,2,4,2,4,2,2,4,2,2,4,1,2,1,1,2,2,1,1,2,4,4,4,4,2,4,2,4,1,2,4,4,2,1,1,16,1,2,2,1,8,4,1,8,8,8,8,8,2,8,4,8,8,4,2,2,8,8,8,8,2,4,8,2,2,8,16,8,8,4,2,2,4,2,1,8,8,1,8,4,8,8,1,4,1,1,1,1,2,1,1,1,1,1,4,1,1,4,8,4,2,1,1,1,8,4,1,1])
theorem col266 : Tall.check dd266 (yy266.take 114) 5 plan266 := by decide +kernel
theorem blockx266w0 : Blocked dd266 yy266 5 114 := terminal smallY266 (by decide +kernel) (Tall.checkSound smallD266 _ col266)
theorem thin266 : Thin dd266 yy266 5 := finalRows smallY266 blockx266w0
theorem limit266 : Span.Limit 12 5 Fast.src266 := Span.submitDirect iso266 Quick.cover266 thin266
#print axioms limit266
def dd267 : Bucket := Quick.dd267
def yy267 : Bucket := Quick.yy267
theorem iso267 : Span.HOK 12 Fast.src267 dd267 [] := by decide +kernel
theorem smallD267 : Tall.Small dd267 := by
  have a : dd267.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY267 : Tall.Small yy267 := by
  have a : yy267.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan267 : Tall.Proof := (.done [2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,1,1,4,2,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,4,2,4,4,4,4,1,1,2,1,1,2,4,4,4,4,1,1,8,1,4])
theorem col267 : Tall.check dd267 (yy267.take 77) 5 plan267 := by decide +kernel
theorem blockx267w0 : Blocked dd267 yy267 5 77 := terminal smallY267 (by decide +kernel) (Tall.checkSound smallD267 _ col267)
theorem thin267 : Thin dd267 yy267 5 := finalRows smallY267 blockx267w0
theorem limit267 : Span.Limit 12 5 Fast.src267 := Span.submitDirect iso267 Quick.cover267 thin267
#print axioms limit267
def dd268 : Bucket := Quick.dd268
def yy268 : Bucket := Quick.yy268
theorem iso268 : Span.HOK 12 Fast.src268 dd268 [] := by decide +kernel
theorem smallD268 : Tall.Small dd268 := by
  have a : dd268.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY268 : Tall.Small yy268 := by
  have a : yy268.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan268 : Tall.Proof := (.done [1,1,4,1,1,4,1,1,1,1,1,1,4,1,1,1,2,4,4,1,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,4,2,4,2,2,1,2,2,2,1,8,8,2,8,2,2,2,1,1,4,2,2,1,1,1,1,2,1,1,4,4,2,2,4,4,1,8,2])
theorem col268 : Tall.check dd268 (yy268.take 74) 5 plan268 := by decide +kernel
theorem blockx268w0 : Blocked dd268 yy268 5 74 := terminal smallY268 (by decide +kernel) (Tall.checkSound smallD268 _ col268)
theorem thin268 : Thin dd268 yy268 5 := finalRows smallY268 blockx268w0
theorem limit268 : Span.Limit 12 5 Fast.src268 := Span.submitDirect iso268 Quick.cover268 thin268
#print axioms limit268
def dd269 : Bucket := Quick.dd269
def yy269 : Bucket := Quick.yy269
theorem iso269 : Span.HOK 12 Fast.src269 dd269 [] := by decide +kernel
theorem smallD269 : Tall.Small dd269 := by
  have a : dd269.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY269 : Tall.Small yy269 := by
  have a : yy269.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan269 : Tall.Proof := (.done [1,2,2,2,2,2,2,1,1,1,1,4,2,1,1,1,1,1,4,2,2,1,2,2,2,2,1,1,4,2,2,4,2,1,1,4,2,4,4,1,1,1,1,1,1,4,4,2,1,1,1,1,1,2,2,1,2,1,1,4,2,1,1,2,1,4,1])
theorem col269 : Tall.check dd269 (yy269.take 67) 5 plan269 := by decide +kernel
theorem blockx269w0 : Blocked dd269 yy269 5 67 := terminal smallY269 (by decide +kernel) (Tall.checkSound smallD269 _ col269)
theorem thin269 : Thin dd269 yy269 5 := finalRows smallY269 blockx269w0
theorem limit269 : Span.Limit 12 5 Fast.src269 := Span.submitDirect iso269 Quick.cover269 thin269
#print axioms limit269
def dd270 : Bucket := Quick.dd270
def yy270 : Bucket := Quick.yy270
theorem iso270 : Span.HOK 12 Fast.src270 dd270 [] := by decide +kernel
theorem smallD270 : Tall.Small dd270 := by
  have a : dd270.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY270 : Tall.Small yy270 := by
  have a : yy270.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan270 : Tall.Proof := (.done [2,2,4,4,16,4,2,4,1,1,1,2,1,2,16,4,1,1,1,16,1,4,16,1,1,2,1,2,2,1,1,4,2,1,8,1,8,1,8,2,2,8,24,8,16,8,8,16,8,8,16,4,4,2,2,16,16,2,2,8,1,1,1,3,1,1,2,1,2,2,2,2,1,1,8,8,2,2,1,1,2,2,2,2,2,1,2,2,2,8,2,2,1,1,2,2,1,8,4,2,4,8,8,2,4,1,4,1,1,1,1,4,1,8,8,8,4,1,1,16,1,1,4,4,4,4,4,4,1,8,1,1])
theorem col270 : Tall.check dd270 (yy270.take 132) 5 plan270 := by decide +kernel
theorem blockx270w0 : Blocked dd270 yy270 5 132 := terminal smallY270 (by decide +kernel) (Tall.checkSound smallD270 _ col270)
theorem thin270 : Thin dd270 yy270 5 := finalRows smallY270 blockx270w0
theorem limit270 : Span.Limit 12 5 Fast.src270 := Span.submitDirect iso270 Quick.cover270 thin270
#print axioms limit270
def dd271 : Bucket := Quick.dd271
def yy271 : Bucket := Quick.yy271
theorem iso271 : Span.HOK 12 Fast.src271 dd271 [] := by decide +kernel
theorem smallD271 : Tall.Small dd271 := by
  have a : dd271.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY271 : Tall.Small yy271 := by
  have a : yy271.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan271 : Tall.Proof := (.done [1,1,1,1,1,1,1,4,1,1,16,2,8,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,1,2,8,1,2,8,1,2,2,2,2,1,1,1,1,1,8,16,1,1,2,4,8,4,2,4,2,4,4,4,4,2,2,4,2,10,8,8,2,2,2,2,2,8,2,2,8,2,2,8,8,2,2,2,2,1,4,4,16,16,16,2,2,4,4,4,2,8,8,2,2,8,2,2,8,2,2,2,2,2,16,8,8,8,2,4,1,4,2,2,2,8,8,8,8,8,8,8,2,16,4,2,2,4,2,2,2,16,2,1,16,1,2,4,2,2,2,4,16,2,1,2,2,1,2,1,2,8,8,8,8,8,8,8,8,1,2,8,8,2])
theorem col271 : Tall.check dd271 (yy271.take 182) 5 plan271 := by decide +kernel
theorem blockx271w0 : Blocked dd271 yy271 5 182 := terminal smallY271 (by decide +kernel) (Tall.checkSound smallD271 _ col271)
theorem thin271 : Thin dd271 yy271 5 := finalRows smallY271 blockx271w0
theorem limit271 : Span.Limit 12 5 Fast.src271 := Span.submitDirect iso271 Quick.cover271 thin271
#print axioms limit271
def dd272 : Bucket := Quick.dd272
def yy272 : Bucket := Quick.yy272
theorem iso272 : Span.HOK 12 Fast.src272 dd272 [] := by decide +kernel
theorem smallD272 : Tall.Small dd272 := by
  have a : dd272.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY272 : Tall.Small yy272 := by
  have a : yy272.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan272 : Tall.Proof := (.done [4,1,8,4,4,4,4,4,4,4,8,2,2,2,2,2,2,2,2,2,1,4,4,4,4,4,2,4,4,4,4,4,4,4,4,2,8,1,8,1,4,2,8,1,1,1,4,1,4,4,1,4,1,4,1,1,2,4,2,2,4,2,1,1,1,1,1,1,1,1,2,8,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,8,1,1,1,1,1,1,8,8,8,1,8,8,1,8,8,8,8,1,1,8,1,1,1,1,8,1,8,8,8,1,4,5,1,1,1,4,1,1,1,1,8,3,8,1,1,1,1,9,1,1,8,4,1,1,1,1,1,1,4,1,1,1,1,8,9,1,1,1,1,1,1,1,1,8,8,1,4,1,8,1,8,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,8,8,8,1,8,8,1,1,8,8,8,1,2,2,8,8,8,2,1,8,1,4,1,1,1,2,1,4,1,1,4,8,2,1,5,1,1,1,1,1,1,4,4,4,4,1,1,1,1,8,8,8,8,8,2,2,1,1,1,1,1,1,1,1,8,8,8,1,8,1,1,1,1,1,1,1,8,8,8,1,1,1,8,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,2,1,1])
theorem col272 : Tall.check dd272 (yy272.take 298) 5 plan272 := by decide +kernel
theorem blockx272w0 : Blocked dd272 yy272 5 298 := terminal smallY272 (by decide +kernel) (Tall.checkSound smallD272 _ col272)
theorem thin272 : Thin dd272 yy272 5 := finalRows smallY272 blockx272w0
theorem limit272 : Span.Limit 12 5 Fast.src272 := Span.submitDirect iso272 Quick.cover272 thin272
#print axioms limit272
end Ribbon
