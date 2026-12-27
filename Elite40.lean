import ZBOut
import Tiled30
import WideScreen40
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd160 : Bucket := Wider.dd160
def yy160 : Bucket := Wider.yy160
theorem smallD160 : Wider.Small dd160 := by
  have a : dd160.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan160 : Wider.Proof := .done [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,2,2,1,1,1,3,1,1,2,1,2,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,2,2,8,4,4,4,4,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,1,2,1,1,2,2,2,1,2,2,1,2,2,2,1,4,4,4,4,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,8,8,2,2,2,2,2,1,1,2,2,2,1,2,1,1,4,4,4,1,1,1,8,1,1]
theorem col160 : Wider.check dd160 yy160 7 plan160 := by decide +kernel
theorem good160 : Wider.Passes dd160 yy160 7 := Wider.checkSound smallD160 _ col160
theorem thin160 : Thin dd160 yy160 7 := plain good160
theorem limit160 : Wider.Avoid 11 7 Wider.hh160 := exclude Wider.agree160 Wider.cover160 thin160
#print axioms limit160
def dd161 : Bucket := Wider.dd161
def yy161 : Bucket := Wider.yy161
theorem smallD161 : Wider.Small dd161 := by
  have a : dd161.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan161 : Wider.Proof := .done [1,2,1,1,1,2,2,2,2,2,2,2,2,2,2,8,8,2,2,1,1,1,2,2,2,2,2,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,8,8,8,8,1,2,2,2,2,2,8,8,8,8,8,8,1,1,4,4,4,4,2,2,2,2,2,2,1,2,2,2,1,8,1,1,1,1,1,1,4,4,4,4,2,1,2,2,2,2,2,2,2,1,2,1,8,1,1,1,1,1,4,4,4,4,4,4,4,2,2,2,1,1,1]
theorem col161 : Wider.check dd161 yy161 7 plan161 := by decide +kernel
theorem good161 : Wider.Passes dd161 yy161 7 := Wider.checkSound smallD161 _ col161
theorem thin161 : Thin dd161 yy161 7 := plain good161
theorem limit161 : Wider.Avoid 11 7 Wider.hh161 := exclude Wider.agree161 Wider.cover161 thin161
#print axioms limit161
def dd162 : Bucket := Wider.dd162
def yy162 : Bucket := Wider.yy162
theorem smallD162 : Wider.Small dd162 := by
  have a : dd162.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan162 : Wider.Proof := .done [1,3,7,3,1,3,2,1,3,1,1,1,3,1,1,1,1,3,2,1,1,1,1,3,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,2,1,3,2,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,2,6,4,4,2,2,4,2,4,1,5,8,1,1,1,1,8,8,8,1,1,8,2,1,8,8,1,3,4,1,1,4,1,1,1,1,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,1,1,3,1,1,1,1,1,1,1,2,1,3,7,3,1,3,1,1,3,1,1,2,6,2,2,2,1,3,1,1,1,2,1,5,1,1,1,4,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,1,5,1,1,4,4,1,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,1,1,1,2,4,4,2,6,2,4,2,2,4,4,1,8,2,4,4,4,2,4,1,8,1,4,1,3,1,1,1,2,1,1,1,1,1,4,1,1,8,1,1,1,1,1,1,4,4,4,4,4,1,3,2,2,1,1,2,2,1,2,1,3,1,2,1,1,1,2,2,2,1,1,1,1,2,1,4,1,1,1,2,4,8,8,4,4,8,2,2,2,8,2,8,4,4,4,4,2,2,2,2,1,2,6,2,2,2,2,2,4,1,2,4,4,4,2,1,2,2,2,2,1,2,2,2,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,4,4,4,1,1,1,1,2,4,8,1,1,5,1,1,1,4,1,1,1,1,4,1,1,4,1,4,4,4,2,1,1,1,4,1,4,4,4,1,4,2,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,8,4,4,4,4,2,2]
theorem col162 : Wider.check dd162 yy162 7 plan162 := by decide +kernel
theorem good162 : Wider.Passes dd162 yy162 7 := Wider.checkSound smallD162 _ col162
theorem thin162 : Thin dd162 yy162 7 := plain good162
theorem limit162 : Wider.Avoid 11 7 Wider.hh162 := exclude Wider.agree162 Wider.cover162 thin162
#print axioms limit162
def dd163 : Bucket := Wider.dd163
def yy163 : Bucket := Wider.yy163
theorem smallD163 : Wider.Small dd163 := by
  have a : dd163.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan163 : Wider.Proof := .done [1,3,7,3,1,3,2,2,3,1,1,2,3,1,1,2,1,3,2,2,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,2,6,2,2,2,2,2,2,2,2,2,3,1,1,2,2,2,1,1,2,2,2,2,6,2,2,2,2,2,2,2,2,2,2,1,3,2,2,1,2,1,2,1,2,2,1,2,2,2,2,2,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1,2,2,2,2,2,2,1,2,1,2,4,4,4,4,4,4,1,2,2,1,3,2,2,1,1,2,2,1,2,1,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,1,2,2,1,1,1,1,2,1,2,3,1,1,2,2,1,2,1,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,1,2,1,1,1,1,2,1,2,1,2,2,2,4,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1]
theorem col163 : Wider.check dd163 yy163 7 plan163 := by decide +kernel
theorem good163 : Wider.Passes dd163 yy163 7 := Wider.checkSound smallD163 _ col163
theorem thin163 : Thin dd163 yy163 7 := plain good163
theorem limit163 : Wider.Avoid 11 7 Wider.hh163 := exclude Wider.agree163 Wider.cover163 thin163
#print axioms limit163
end Narrow
