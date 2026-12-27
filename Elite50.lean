import ZBOut
import Tiled30
import WideScreen50
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd200 : Bucket := Wider.dd200
def yy200 : Bucket := Wider.yy200
theorem smallD200 : Wider.Small dd200 := by
  have a : dd200.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan200 : Wider.Proof := .done [4,16,4,4,4,4,4,4,4,4,2,4,4,4,4,1,1,2,2,16,1,2,2,2,2,2,1,1,2,4,16,1,1,4,8,1,1,8,2,1,8,16,4,8,8,8,1,1,8,4,4,1,4,2,8,8,8,1,8,8]
theorem col200 : Wider.check dd200 yy200 7 plan200 := by decide +kernel
theorem good200 : Wider.Passes dd200 yy200 7 := Wider.checkSound smallD200 _ col200
theorem thin200 : Thin dd200 yy200 7 := plain good200
theorem limit200 : Wider.Avoid 11 7 Wider.hh200 := exclude Wider.agree200 Wider.cover200 thin200
#print axioms limit200
def dd201 : Bucket := Wider.dd201
def yy201 : Bucket := Wider.yy201
theorem smallD201 : Wider.Small dd201 := by
  have a : dd201.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan201 : Wider.Proof := .done [4,4,4,16,8,8,8,4,4,4,4,8,16,16,16,16,16,16,8,1,4,4,8,4,4,8,32,4,2,2,32,1,2,4,4,4,16,32,16,16,32,8,8,2,1,8,4,2,2,16,8,1,1,16,1,16,16,2,2,8,2,4,4,2,8,8,2,2,4,2,2,32,4,2,2,2,2,2,2,2,1,2,2,2,2,4,4,8,1,2,3,1,2,1,1,1,1,1,1,16,4,4,8,1,8,1,2,8,8,8,8,8,1,8,2,4,8,8,8,8,8,16,16,16,16,16,16,16,32,4,4,32,4,4,5,4,1,1,1,1,4,1,4,1,1,1,1,1,1,2,2,2,4,2,8,1,2,4,32,8,2,2,2,2,2,2,2,8,8,16,32,1,2,2,1,2,1,1,1,8,1,16,1,2]
theorem col201 : Wider.check dd201 yy201 7 plan201 := by decide +kernel
theorem good201 : Wider.Passes dd201 yy201 7 := Wider.checkSound smallD201 _ col201
theorem thin201 : Thin dd201 yy201 7 := plain good201
theorem limit201 : Wider.Avoid 11 7 Wider.hh201 := exclude Wider.agree201 Wider.cover201 thin201
#print axioms limit201
def dd202 : Bucket := Wider.dd202
def yy202 : Bucket := Wider.yy202
theorem smallD202 : Wider.Small dd202 := by
  have a : dd202.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan202 : Wider.Proof := .done [4,4,8,8,4,8,2,4,16,4,4,8,8,8,8,16,8,8,8,8,8,4,8,8,16,8,4,4,4,12,4,8,4,4,4,32,8,4,4,8,4,2,8,32,8,2,6,4,2,4,2,4,4,4,4,4,2,2,8,8,8,4,16,4,4,4,4,4,4,12,4,4,4,4,4,8,4,4,4,4,8,4,2,1,2,8,32,32,8,4,8,8,16,4,4,16,4,4,2,2,1,2,4,16,4,8,8,32,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,8,4,4,1,8,8,1,1,1,32,1,1,8,8,2,16,16,32,2,2,16,2,2,1,1,2,1,32,1,2,3,8,1,1,1,2,1,1,1,1,1,1,1,16,1,1,16,1,1,2,2,1,2,1,8,1,1,8,8,8,1,2,1,2,1,3,1,1,1,1,1,2,1,1,2,1,2,1,2,1,1,1,1,1,1,2,1,2,2,2,8,2,2,8,1,4,2,1,1,1,1,2,2,1,1,1,32,1,1,16,16,16,1,2,1,1,1,1,1,1,1,1,2,2,8,1,1,8,16,16,8,8,1,1,4,1,16,4,8,4,4,16,1,1,1,2]
theorem col202 : Wider.check dd202 yy202 7 plan202 := by decide +kernel
theorem good202 : Wider.Passes dd202 yy202 7 := Wider.checkSound smallD202 _ col202
theorem thin202 : Thin dd202 yy202 7 := plain good202
theorem limit202 : Wider.Avoid 11 7 Wider.hh202 := exclude Wider.agree202 Wider.cover202 thin202
#print axioms limit202
def dd203 : Bucket := Wider.dd203
def yy203 : Bucket := Wider.yy203
theorem smallD203 : Wider.Small dd203 := by
  have a : dd203.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan203 : Wider.Proof := .done [2,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,33,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,16,1,1,1,1,1,16,1,1,2,2,32,32,2,34,2,2,2,2,2,2,2,32,2,2,2,1,2,1,2,2,1,1,1,8,2,2,2,32,1,2,2,16,32,16,1,1,2,2,16,2,8,2,8,16,8,2,8,2,4,16,4,4,1,1,1,4,4,2,2,2,4,2,32,1,4,1,4,2,32,8,4,4,16,2,8,8,2,32,2,8,2,16,2,1,16,1,4,2,2,1,1,1,1,1,1,1,16,16,16,1,8,32,16,16,4,1,16,1,16,32,1,1,1,4,4,1,1,1,1,16,4,1,1,8,1,1,1,1,4,2,2,16,2,1,8,4,64,16,16,4,4,2,2,32,16,16,16,2,2,2,2,2,2,4,2,16,2,2,32,8,2,4,2,2,2,2,8,16,2,4,4,4,8,4,4,16,8,8,16,4,4,8,16,8,4,32,4,4,2,4,8,2,2,2,8,8]
theorem col203 : Wider.check dd203 yy203 7 plan203 := by decide +kernel
theorem good203 : Wider.Passes dd203 yy203 7 := Wider.checkSound smallD203 _ col203
theorem thin203 : Thin dd203 yy203 7 := plain good203
theorem limit203 : Wider.Avoid 11 7 Wider.hh203 := exclude Wider.agree203 Wider.cover203 thin203
#print axioms limit203
end Narrow
