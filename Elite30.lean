import ZBOut
import Tiled30
import WideScreen30
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd120 : Bucket := Wider.dd120
def yy120 : Bucket := Wider.yy120
theorem smallD120 : Wider.Small dd120 := by
  have a : dd120.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan120 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,5,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,3,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,4,1,1,2,1,3,1,1,1,2,1,3,1,1,1,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,2,2,1,1,1,1,1,1,1,2,2,4,4,2,2,4,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,2,1,1,1,1,1,1,1,2,2,2,2,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1]
theorem col120 : Wider.check dd120 yy120 7 plan120 := by decide +kernel
theorem good120 : Wider.Passes dd120 yy120 7 := Wider.checkSound smallD120 _ col120
theorem thin120 : Thin dd120 yy120 7 := plain good120
theorem limit120 : Wider.Avoid 11 7 Wider.hh120 := exclude Wider.agree120 Wider.cover120 thin120
#print axioms limit120
def dd121 : Bucket := Wider.dd121
def yy121 : Bucket := Wider.yy121
theorem smallD121 : Wider.Small dd121 := by
  have a : dd121.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan121 : Wider.Proof := .done [2,2,2,2,1,3,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,2,2,1,2,2,2,8,1,1,2,2,1,8,2,1,1,1,8,1,8,8,8,8,2,8,8,8,8,16,8,2,1,1,1,1,1,8,16,1,1,8,8,8,2,1,2,8,8,8,8,2,8,2,2,1,1,2,1,2,1,1,2,2,16,2,1,1,2,2,2,1,1,2,1,2,10,2,2,2,2,2,8,2,2,2,1,1,1,1,8,8,8,1,2,1,1,1,8,2,2,2,2,8,2,2,2,2,16,8,8,8,1,16,1,8,16,8,8,2,2,2,2,2,8,1,1,1,2,1,8,8,8,2,1,1,1,8,8,2,2,8,2,1,2,8,8,2,2,2,1,2,8,8,8,8,2,1,1,1,8,24,8,16,8,8,8,8,8,8,8,8,8,8,8,8,1,4,1,1,1,1,8,2,2,2,8,4,2,2,2,2,2,8,16,8,8,8,1,8,1,1,8,2,1,1,8,1,8,8,8,8,1,8,8,8,8,8,1,4,4,4,4,4,4,4,4,4,8,1,1,2,8]
theorem col121 : Wider.check dd121 yy121 7 plan121 := by decide +kernel
theorem good121 : Wider.Passes dd121 yy121 7 := Wider.checkSound smallD121 _ col121
theorem thin121 : Thin dd121 yy121 7 := plain good121
theorem limit121 : Wider.Avoid 11 7 Wider.hh121 := exclude Wider.agree121 Wider.cover121 thin121
#print axioms limit121
def dd122 : Bucket := Wider.dd122
def yy122 : Bucket := Wider.yy122
theorem smallD122 : Wider.Small dd122 := by
  have a : dd122.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan122 : Wider.Proof := .done [2,8,8,8,1,3,1,1,1,1,1,9,1,1,1,8,8,1,1,1,1,2,3,1,2,1,8,1,8,2,1,1,8,8,8,1,1,8,1,8,1,8,1,4,1,8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,1,1,1,8,8,1,8,1,1,8,1,8,2,8,1,8,1,1,1,1,2,1,1,1,8,8,8,2,1,1,1,1,8,8,8,8,8,8,8,2,2,8,2,2,8,1,2,1,2,8,8,8,8,1,4,8,4,8,8,2,1,1,1,2,8,1,8,1,1,2,2,1,2,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]
theorem col122 : Wider.check dd122 yy122 7 plan122 := by decide +kernel
theorem good122 : Wider.Passes dd122 yy122 7 := Wider.checkSound smallD122 _ col122
theorem thin122 : Thin dd122 yy122 7 := plain good122
theorem limit122 : Wider.Avoid 11 7 Wider.hh122 := exclude Wider.agree122 Wider.cover122 thin122
#print axioms limit122
def dd123 : Bucket := Wider.dd123
def yy123 : Bucket := Wider.yy123
theorem smallD123 : Wider.Small dd123 := by
  have a : dd123.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan123 : Wider.Proof := .done [1,1,1,1,1,1,1,3,7,3,1,5,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,3,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,6,2,4,2,2,2,1,2,2,1,2,2,2,2,1,2,2,2,1,1,1,4,2,2,1,1,2,3,2,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,2,1,1,3,1,1,1,1,1,1,3,1,1,2,1,1,1,1,3,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,2,3,2,2,2,2,1,2,2,1,3,2,1,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,2,1,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,3,1,1,1,1,2,2,1,1,1,1,1,1,1,1,2,1,2,2,1,2,2,2,2,1,2,2,1,2,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,3,1,1,4,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,4,2,2,2,2,2,1,1,1,2,1,2,2,4,2,1,1,4,4,1,1,1,3,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,1,1,1,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,1,1,2,1,1]
theorem col123 : Wider.check dd123 yy123 7 plan123 := by decide +kernel
theorem good123 : Wider.Passes dd123 yy123 7 := Wider.checkSound smallD123 _ col123
theorem thin123 : Thin dd123 yy123 7 := plain good123
theorem limit123 : Wider.Avoid 11 7 Wider.hh123 := exclude Wider.agree123 Wider.cover123 thin123
#print axioms limit123
end Narrow
