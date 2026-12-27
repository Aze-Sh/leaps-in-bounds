import ZBOut
import Tiled30
import WideScreen42
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd168 : Bucket := Wider.dd168
def yy168 : Bucket := Wider.yy168
theorem smallD168 : Wider.Small dd168 := by
  have a : dd168.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan168 : Wider.Proof := .done [2,2,1,1,1,1,2,2,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,6,6,2,2,2,2,2,2,2,18,2,2,2,2,2,2,2,1,1,2,2,2,1,2,2,2,1,1,1,2,2,2,2,2,2,2,1,2,4,2,2,2,1,1,1,1,4,1,2,2,2,1,2,2,1,1,1,4,4,4,4,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,6,2,4,2,6,2,2,2,4,2,2,1,1,2,3,1,1,4,2,1,2,2,1,4,4,1,1,2,4,4,4,1,1,1,1,1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,1,1,1,1,1,8,4,1,1,1,1,4,4,4,8,2,8,2,8,8,8,8,2,8,1,2,2,2,2,4,6,2,2,2,6,2,2,2,2,2,4,2,4,4,1,3,1,2,8,2,1,2,1,2,2,8,8,8,4,4,4,4,8,4,4,4,2,2,1,8,4,4,2,2,8,8,8,4,8,8,2,1,1,1,1,1,4,1,8,1,8,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,4,2,2,2,4,8,8,1,8,8,2,4,1,4,1]
theorem col168 : Wider.check dd168 yy168 7 plan168 := by decide +kernel
theorem good168 : Wider.Passes dd168 yy168 7 := Wider.checkSound smallD168 _ col168
theorem thin168 : Thin dd168 yy168 7 := plain good168
theorem limit168 : Wider.Avoid 11 7 Wider.hh168 := exclude Wider.agree168 Wider.cover168 thin168
#print axioms limit168
def dd169 : Bucket := Wider.dd169
def yy169 : Bucket := Wider.yy169
theorem smallD169 : Wider.Small dd169 := by
  have a : dd169.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan169 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,2,2,1,3,1,2,2,2,2,2,1,3,2,1,2,2,2,2,1,3,1,1,1,1,1,1,1,1,3,2,1,1,1,2,1,2,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,2,1,1,2,2,1,1,1,2,2,1,1,2,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,2,1,2,2,1,2,1,2,1,3,7,3,1,3,1,1,3,1,1,1,3,1,2,2,1,3,1,1,1,2,1,3,2,1,2,2,2,1,1,3,1,1,1,1,2,2,1,3,1,1,1,2,1,2,1,1,1,2,1,3,2,1,1,1,1,2,2,2,1,2,1,1,1,3,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,3,1,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,1,1,3,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
theorem col169 : Wider.check dd169 yy169 7 plan169 := by decide +kernel
theorem good169 : Wider.Passes dd169 yy169 7 := Wider.checkSound smallD169 _ col169
theorem thin169 : Thin dd169 yy169 7 := plain good169
theorem limit169 : Wider.Avoid 11 7 Wider.hh169 := exclude Wider.agree169 Wider.cover169 thin169
#print axioms limit169
def dd170 : Bucket := Wider.dd170
def yy170 : Bucket := Wider.yy170
theorem smallD170 : Wider.Small dd170 := by
  have a : dd170.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan170 : Wider.Proof := .done [1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,2,2,1,2,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,1,2,1,2,2,2,2,2,1,1,3,1,1,1,1,1,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,4,2,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
theorem col170 : Wider.check dd170 yy170 7 plan170 := by decide +kernel
theorem good170 : Wider.Passes dd170 yy170 7 := Wider.checkSound smallD170 _ col170
theorem thin170 : Thin dd170 yy170 7 := plain good170
theorem limit170 : Wider.Avoid 11 7 Wider.hh170 := exclude Wider.agree170 Wider.cover170 thin170
#print axioms limit170
def dd171 : Bucket := Wider.dd171
def yy171 : Bucket := Wider.yy171
theorem smallD171 : Wider.Small dd171 := by
  have a : dd171.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan171 : Wider.Proof := .done [1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,2,2,1,1,1,1,1,2,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1,1,3,1,1,1,1,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,2,1,1,1,3,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,4,1,1,1,1,1,2,2,2,1,1,1,2,1,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,2,2,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,4,2,1,2,1,2,1,2,4,4,4,2,1,1,2,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,2,8,8,8,2,1,1,1,1]
theorem col171 : Wider.check dd171 yy171 7 plan171 := by decide +kernel
theorem good171 : Wider.Passes dd171 yy171 7 := Wider.checkSound smallD171 _ col171
theorem thin171 : Thin dd171 yy171 7 := plain good171
theorem limit171 : Wider.Avoid 11 7 Wider.hh171 := exclude Wider.agree171 Wider.cover171 thin171
#print axioms limit171
end Narrow
