import ZBOut
import Tiled30
import WideScreen46
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd184 : Bucket := Wider.dd184
def yy184 : Bucket := Wider.yy184
theorem smallD184 : Wider.Small dd184 := by
  have a : dd184.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan184 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1]
theorem col184 : Wider.check dd184 yy184 7 plan184 := by decide +kernel
theorem good184 : Wider.Passes dd184 yy184 7 := Wider.checkSound smallD184 _ col184
theorem thin184 : Thin dd184 yy184 7 := plain good184
theorem limit184 : Wider.Avoid 11 7 Wider.hh184 := exclude Wider.agree184 Wider.cover184 thin184
#print axioms limit184
def dd185 : Bucket := Wider.dd185
def yy185 : Bucket := Wider.yy185
theorem smallD185 : Wider.Small dd185 := by
  have a : dd185.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan185 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,3,2,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,2,6,2,2,2,2,2,2,2,2,2,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,2,2,2,2,2,1,1,3,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,4,2,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
theorem col185 : Wider.check dd185 yy185 7 plan185 := by decide +kernel
theorem good185 : Wider.Passes dd185 yy185 7 := Wider.checkSound smallD185 _ col185
theorem thin185 : Thin dd185 yy185 7 := plain good185
theorem limit185 : Wider.Avoid 11 7 Wider.hh185 := exclude Wider.agree185 Wider.cover185 thin185
#print axioms limit185
def dd186 : Bucket := Wider.dd186
def yy186 : Bucket := Wider.yy186
theorem smallD186 : Wider.Small dd186 := by
  have a : dd186.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan186 : Wider.Proof := .done [1,3,7,3,1,3,1,2,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,1,1,1,1,1,1,1,1,2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,1,1,1,1,1,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,8,8,8,8,8,8,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,2,8,4,2,1,1,1,1,2]
theorem col186 : Wider.check dd186 yy186 7 plan186 := by decide +kernel
theorem good186 : Wider.Passes dd186 yy186 7 := Wider.checkSound smallD186 _ col186
theorem thin186 : Thin dd186 yy186 7 := plain good186
theorem limit186 : Wider.Avoid 11 7 Wider.hh186 := exclude Wider.agree186 Wider.cover186 thin186
#print axioms limit186
def dd187 : Bucket := Wider.dd187
def yy187 : Bucket := Wider.yy187
theorem smallD187 : Wider.Small dd187 := by
  have a : dd187.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan187 : Wider.Proof := .done [16,16,2,16,2,1,2,2,16,16,2,16,2,2,4,1,1,2,2,1,1,8,1,8,8,2,3,2,2,2,1,1,2,1,2,2,2,2,2,2,2,8,8,2,1,1,4,1,8,8,8,2,2,1,2,2,2,2,2,2,2,4,4,4,2,2,4,4,4,4,1,4,4,1,16,2,2,4,2,2,8,2,4,4,2,8,24,8,8,8,8,8,8,8,4,8,8,8,8,8,8,4,16,4,4,8,16,16,16,2,2,2,8,24,8,8,8,8,8,8,8,8,8,8,8,1,3,1,1,1,1,1,1,1,8,1,1,2,3,1,2,1,1,3,2,1,2,2,1,3,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,2,1,1,2,2,2,2,1,5,1,1,1,1,1,1,1,1,8,1,8,1,1,1,1,4,2,1,16,8,16,2,1,8,2,2,1,2,16,1,8,8,16,8,1,1,1,4,1,1,4,8,4,4,1,4,1,1,1,1,4,1,4,4,1,2,4,1,1,1,1,1,1,1,1,4,8,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,4,8,8,4,8,8,1,1,1,8,1,8,4,2,8,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,8,8,16,2,2,1,1]
theorem col187 : Wider.check dd187 yy187 7 plan187 := by decide +kernel
theorem good187 : Wider.Passes dd187 yy187 7 := Wider.checkSound smallD187 _ col187
theorem thin187 : Thin dd187 yy187 7 := plain good187
theorem limit187 : Wider.Avoid 11 7 Wider.hh187 := exclude Wider.agree187 Wider.cover187 thin187
#print axioms limit187
end Narrow
