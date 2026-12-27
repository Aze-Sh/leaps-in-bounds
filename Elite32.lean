import ZBOut
import Tiled30
import WideScreen32
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd128 : Bucket := Wider.dd128
def yy128 : Bucket := Wider.yy128
theorem smallD128 : Wider.Small dd128 := by
  have a : dd128.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan128 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,1,2,1,1,1,1,2,1,1,1,1,1,1,1,2,2,2,2,4,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,1,3,1,1,1,1,1,1,1,1,1,1,4,1,1,8,1,1,1,1,1,1,1,1,1,1,4,1,8,8,8,8,8,4,4,1,1,1,1,1,2,2,4,1,1,1,1,1,3,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,2,1,1,1,1,1,1,2,1,1,1,1,2,4,4,2,4,4,8,8,8,8,8,4,1,1,1,4,4,8,4,8,8,8,8,8,8,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
theorem col128 : Wider.check dd128 yy128 7 plan128 := by decide +kernel
theorem good128 : Wider.Passes dd128 yy128 7 := Wider.checkSound smallD128 _ col128
theorem thin128 : Thin dd128 yy128 7 := plain good128
theorem limit128 : Wider.Avoid 11 7 Wider.hh128 := exclude Wider.agree128 Wider.cover128 thin128
#print axioms limit128
def dd129 : Bucket := Wider.dd129
def yy129 : Bucket := Wider.yy129
theorem smallD129 : Wider.Small dd129 := by
  have a : dd129.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan129 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,2,1,3,1,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,2,1,1,1,1,1,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,1,1,1,1,1,2,2,1,1,1,1,2,2,1,2,2,1,2,1,2,1,1,1,1,1,1,1,1,2,1,3,1,2,1,1,1,1,1,1,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,4,4,4,1,1,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1]
theorem col129 : Wider.check dd129 yy129 7 plan129 := by decide +kernel
theorem good129 : Wider.Passes dd129 yy129 7 := Wider.checkSound smallD129 _ col129
theorem thin129 : Thin dd129 yy129 7 := plain good129
theorem limit129 : Wider.Avoid 11 7 Wider.hh129 := exclude Wider.agree129 Wider.cover129 thin129
#print axioms limit129
def dd130 : Bucket := Wider.dd130
def yy130 : Bucket := Wider.yy130
theorem smallD130 : Wider.Small dd130 := by
  have a : dd130.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan130 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,3,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,3,1,2,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,4,1,1,1,1,2,2,3,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,8,8,8,8,8,1,1,2,2,4,4,1,2,1,4,2,4,2,1,1,3,1,1,1,2,1,1,1,1,3,1,1,1,1,2,1,2,2,1,1,2,4,4,2,1,2,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,2,1,1,1,4,4,8,8,8,8,8,1,1,2,4,4,4,2,4,4,1,4,1,1,2,1,2,2,4,1,4,4,2,8,8,8,8,8,8,8,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,8,8]
theorem col130 : Wider.check dd130 yy130 7 plan130 := by decide +kernel
theorem good130 : Wider.Passes dd130 yy130 7 := Wider.checkSound smallD130 _ col130
theorem thin130 : Thin dd130 yy130 7 := plain good130
theorem limit130 : Wider.Avoid 11 7 Wider.hh130 := exclude Wider.agree130 Wider.cover130 thin130
#print axioms limit130
def dd131 : Bucket := Wider.dd131
def yy131 : Bucket := Wider.yy131
theorem smallD131 : Wider.Small dd131 := by
  have a : dd131.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan131 : Wider.Proof := .done [1,3,7,5,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,5,1,1,1,1,1,2,3,1,1,1,1,2,1,1,1,3,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,4,1,4,1,1,1,1,1,1,1,1,1,1,1,4,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,4,4,4,1,1,2,2,2,2,1,1,2,1,1,1,1,2,2,1,1,1,4,1,1,2,2,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2]
theorem col131 : Wider.check dd131 yy131 7 plan131 := by decide +kernel
theorem good131 : Wider.Passes dd131 yy131 7 := Wider.checkSound smallD131 _ col131
theorem thin131 : Thin dd131 yy131 7 := plain good131
theorem limit131 : Wider.Avoid 11 7 Wider.hh131 := exclude Wider.agree131 Wider.cover131 thin131
#print axioms limit131
end Narrow
