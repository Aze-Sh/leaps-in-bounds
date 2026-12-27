import ZBOut
import Tiled30
import WideScreen114
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd456 : Bucket := Wider.dd456
def yy456 : Bucket := Wider.yy456
theorem smallD456 : Wider.Small dd456 := by
  have a : dd456.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan456 : Wider.Proof := .done [8,16,2,2,2,2,16,2,2,3,1,2,2,1,1,16,16,16,16,16,16,1,16,1,2,2,2,2,1,1,32,32,2,2,2,2,16,16,2,2,2,1,1,1,1,1,16,2,2,16,4,4,4,4,8,8,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,8,8,4,32,16,4,32,32,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,2,2,8,4,2,6,8,2,2,2,8,2,2,32,4,4,2,4,4,4,4,2,2,2,2,16,2,2,4,16,4,4,4,2,2,2,4,2,2,4,4,4,2,2,4,1,1,32,4,2,4,4,16,16,2,1,1,4,2,4,4,4,8,8,1,8,1,8,8,2,2,8,8,8,8,8,8,8,8,1,16,8,2,1,8,2,2,2,2,1,1,3,1,2,1,1,1,1,8,1,1,2,2,1,2,8,8,2,1,1,2,1,2,16,8,1,1,1,1,1,1,1,64,32,16,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,16,4,8,4,8,8,8,2,1,1,8,8,4,4,8,4,4,8,4,4,1,2,2,2,1,8,2,2,2,2,8,1,8,1,32,1]
theorem col456 : Wider.check dd456 yy456 10 plan456 := by decide +kernel
theorem good456 : Wider.Passes dd456 yy456 10 := Wider.checkSound smallD456 _ col456
theorem thin456 : Thin dd456 yy456 10 := plain good456
theorem limit456 : Wider.Avoid 12 10 Wider.hh456 := exclude Wider.agree456 Wider.cover456 thin456
#print axioms limit456
def dd457 : Bucket := Wider.dd457
def yy457 : Bucket := Wider.yy457
theorem smallD457 : Wider.Small dd457 := by
  have a : dd457.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan457 : Wider.Proof := .done [16,32,4,2,32,2,8,8,8,4,8,4,4,4,4,8,8,4,4,12,4,4,4,4,8,4,4,8,4,128,4,64,4,4,4,8,8,4,12,4,4,8,4,4,12,4,4,4,4,64,8,8,4,4,8,4,4,8,24,8,8,8,8,8,8,8,4,16,64,64,64,4,4,12,8,64,4,4,8,4,4,8,4,4,4,4,8,4,4,4,2,4,2,4,4,4,8,64,8,8,8,4,4,2,2,32,8,64,8,8,16,8,4,4,4,4,4,4,4,16,8,4,4,8,8,8,4,16,4,4,8,8,8,8,4,12,8,4,8,4,4,8,4,4,4,8,4,8,4,16,8,4,8,8,8,4,4,8,8,2,2,8,2,2,2,16,2,2,2,4,8,8,8,8,8,8,8,8,2,2,2,16,32,2,8,64,1,1,1,32,32,32,1,1,1,32,1,1,1,32,32,32,32,1,1,3,1,1,1,1,1,1,1,64,1,1,1,1,1,1,1,1,2,1,32,32,16,16,1,1,1,1,64,1,1,4,1,1,1,1,2,2,1,1,1,32,8,1,32,8,32,2,1,1,2,8,8,2,4,4,64,8,4,4,1,2,2,4,4,4,4,4,4,4,8,4,4,4,4,1,17,1,1,1,1,1,64,1,1,1,32,1,4,1,1,9,16,16,16,1,1,4,64,64,32,16,16,16,64,64,16,4,1,2,2,16,1,2,2,64,2,16,16,16,4,2,8,8,32,1,9,16,1,9,8,1,1,9,8,1,1,8,8,8,1,1,1,1,4,12,4,4,1,4,8,8,8,4,4,8,8,8,8,8,8,8,8,8,4,4,4,4,4,8,1,1,1,8,1,8,8,4,64,64,4,4,64,16,4,6,2,16,4,2,16,16,8,4,2,4,2,2,8,4,16,2,1,1,4,2,8,2,1,64,64,4,1,1,4,12,4,4,4,4,4,4,4,4,4,4,8,4,4,2,4,4,1,1,2,64,1,1,1,1,1,32,16,8,16,1,1,1,1,4,4,4,4,4,4,64,8,2,16,16,1,2,1,16,16,8,4,4,8,1,1,1,16,8,8,8,8,16,8,1,8,32,32,32,16,16,1,4,8,8,8,32,8,8,8,8,1,8,16,2,16,1,1,1,16]
theorem col457 : Wider.check dd457 yy457 10 plan457 := by decide +kernel
theorem good457 : Wider.Passes dd457 yy457 10 := Wider.checkSound smallD457 _ col457
theorem thin457 : Thin dd457 yy457 10 := plain good457
theorem limit457 : Wider.Avoid 12 10 Wider.hh457 := exclude Wider.agree457 Wider.cover457 thin457
#print axioms limit457
def dd458 : Bucket := Wider.dd458
def yy458 : Bucket := Wider.yy458
theorem smallD458 : Wider.Small dd458 := by
  have a : dd458.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan458 : Wider.Proof := .done [2,1,32,64,64,64,2,2,64,32,32,2,32,32,8,8,8,8,8,24,8,8,8,8,16,8,64,32,16,32,16,8,32,32,32,8,32,64,4,4,4,12,4,8,4,8,4,8,4,8,8,8,8,8,8,8,32,64,8,32,8,32,16,32,16,32,8,8,32,8,8,8,32,32,1,64,16,32,1,65,1,1,1,1,1,64,1,1,64,1,64,64,1,4,4,12,8,4,4,4,8,64,8,8,64,1,1,64,32,64,64,8,8,8,4,4,8,32,32,4,4,4,1,1,4,2,2,2,2,2,2,3,1,2,1,2,1,1,1,2,1,1,2,1,2,2,1,16,8,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,8,2,2,2,1,8,8,2,2,8,8,32,8,8,8,1,1,8,8,1,2,8,8,8,8,16,16,16,8,40,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,2,32,1,1,1,1,1,4,8,8,2,32,32,32,1,1,8,8,8,16,8,8,8,8,8,8,2,4,64,4,32,4,16,16,16,16,16,16,4,4,1,4,4,1,1,32,4,32,4,4,64,8,2,64,4,64,4,64,8,64,8,8,8,4,4,8,16,8,64,8,8,8,8,8,8,32,16,4,16,16,64,4,4,1,4,16,4,12,8,4,12,4,8,4,12,4,8,4,4,8,4,8,8,8,8,8,8,4,4,4,4,4,4,4,4,8,4,32,8,16,8,8,32,8,64,4,64,1,1,1,16,1,2,3,1,16,1,1,1,1,1,4,1,32,1,4,8,8,8,1,1,1,16,4,4,4,4,64,4,4,4,4,4,1,16,2,2,2,2,2,2,2,2,2,2,4,4,1,8,8,8,8,8,2,16,32,1,1,1,1,1,1,1,1,8,8,16,8,2,2,2,32,1,1,1,1,1,1,8,8,8,1,1]
theorem col458 : Wider.check dd458 yy458 10 plan458 := by decide +kernel
theorem good458 : Wider.Passes dd458 yy458 10 := Wider.checkSound smallD458 _ col458
theorem thin458 : Thin dd458 yy458 10 := plain good458
theorem limit458 : Wider.Avoid 12 10 Wider.hh458 := exclude Wider.agree458 Wider.cover458 thin458
#print axioms limit458
def dd459 : Bucket := Wider.dd459
def yy459 : Bucket := Wider.yy459
theorem smallD459 : Wider.Small dd459 := by
  have a : dd459.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan459 : Wider.Proof := .done [1,16,4,4,2,2,2,4,2,16,8,1,4,1,1,1,1,4,1,4,1,1,1,16,4,4,1,1,1,2,4,2,2,2,2,2,2,2,2,2,2,2,4,4,4,2,4,4,4,2,4,4,4,4,4,2,2,2,32,2,1,2,8,1,2,32,2,2,8,2,2,2,1,2,2,1,8,16,8,1,2,1,1,8,1,2,1,1,4,1,1,2,2,8,4,8,8,8,8,8,1,1,8,32,2,8,1,8,1,1,2,8,8,1,1,1,1,8,8,8,8,8,8,8,2,4,2,2,2,2,2,2,32,2,2,2,16,16,2,16,1,16,1,8]
theorem col459 : Wider.check dd459 yy459 10 plan459 := by decide +kernel
theorem good459 : Wider.Passes dd459 yy459 10 := Wider.checkSound smallD459 _ col459
theorem thin459 : Thin dd459 yy459 10 := plain good459
theorem limit459 : Wider.Avoid 12 10 Wider.hh459 := exclude Wider.agree459 Wider.cover459 thin459
#print axioms limit459
end Narrow
