import ZBOut
import Tiled30
import WideScreen43
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd172 : Bucket := Wider.dd172
def yy172 : Bucket := Wider.yy172
theorem smallD172 : Wider.Small dd172 := by
  have a : dd172.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan172 : Wider.Proof := .done [1,5,7,3,1,5,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,4,4,4,4,2,2,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,4,4,4,2,2,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,2,1,2,1,2,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,2,1,1,1]
theorem col172 : Wider.check dd172 yy172 7 plan172 := by decide +kernel
theorem good172 : Wider.Passes dd172 yy172 7 := Wider.checkSound smallD172 _ col172
theorem thin172 : Thin dd172 yy172 7 := plain good172
theorem limit172 : Wider.Avoid 11 7 Wider.hh172 := exclude Wider.agree172 Wider.cover172 thin172
#print axioms limit172
def dd173 : Bucket := Wider.dd173
def yy173 : Bucket := Wider.yy173
theorem smallD173 : Wider.Small dd173 := by
  have a : dd173.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan173 : Wider.Proof := .done [1,4,4,2,2,2,8,2,8,8,8,8,8,4,16,16,2,2,2,16,2,16,8,2,2,8,4,4,4,4,4,4,16,16,4,2,2,16,8,8,1,1,1,2,4,2,1,1,2,8,2,2,2,8,8,8,2,2,2,2,32,2,2,2,2,8,16,1,4,1,2,4,2,2,2,4,1,2,8,2,2,8,2,4,8,4,4,4,4,4,4,8,8,8,2,8,8,16,16,1,4,1,1,2,1,8,8,8,2,8,16,16]
theorem col173 : Wider.check dd173 yy173 7 plan173 := by decide +kernel
theorem good173 : Wider.Passes dd173 yy173 7 := Wider.checkSound smallD173 _ col173
theorem thin173 : Thin dd173 yy173 7 := plain good173
theorem limit173 : Wider.Avoid 11 7 Wider.hh173 := exclude Wider.agree173 Wider.cover173 thin173
#print axioms limit173
def dd174 : Bucket := Wider.dd174
def yy174 : Bucket := Wider.yy174
theorem smallD174 : Wider.Small dd174 := by
  have a : dd174.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan174 : Wider.Proof := .done [2,2,2,2,2,2,2,10,2,10,2,2,2,2,2,2,6,2,2,2,2,2,2,2,2,3,1,2,2,1,1,1,2,2,2,2,1,1,2,2,2,2,1,1,3,2,2,1,2,1,1,1,1,1,2,2,2,2,3,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,2,2,2,1,16,1,2,1,1,1,1,8,1,1,2,2,2,2,2,2,2,2,2,2,3,1,1,2,2,1,1,1,1,2,2,1,3,1,2,2,1,2,1,1,1,1,1,2,1,2,2,2,2,2,2,2,2,2,2,1,1,8,4,4,2,2,2,2,2,1,1,1,1,1,1,1,3,1,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,2,4,2,1,8,1,1,2,2,1,2,1,1,2,1,8,1,1,1,8,1,1,1,1,1,1,1,1,1,16,2,8,1,4,1,4,4,8,4,1,2,2,2,2,1,2,2,1,1,1,1,4,1,1,2,1,1,2,2,4,1,4,1,8,2,1,1,2,2,1,2,1,4,16,4,4,1,1,4,4,4,1,4,1,1,1,1,1,1,1,4,1,1,4,4,4]
theorem col174 : Wider.check dd174 yy174 7 plan174 := by decide +kernel
theorem good174 : Wider.Passes dd174 yy174 7 := Wider.checkSound smallD174 _ col174
theorem thin174 : Thin dd174 yy174 7 := plain good174
theorem limit174 : Wider.Avoid 11 7 Wider.hh174 := exclude Wider.agree174 Wider.cover174 thin174
#print axioms limit174
def dd175 : Bucket := Wider.dd175
def yy175 : Bucket := Wider.yy175
theorem smallD175 : Wider.Small dd175 := by
  have a : dd175.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan175 : Wider.Proof := .done [1,4,4,2,4,8,8,16,4,4,4,4,16,4,8,2,4,4,4,4,2,2,4,2,4,1,2,2,8,8,2,2,4,16,16,2,2,2,2,2,2,4,2,2,2,2,4,8,32,8,8,8,8,2,32,32,32,32,32,4,2,2,16,4,1,1,1,1,1,1,8,8,8,1,2,16,16,16,16,16,8,8,8,8,8,8,8,8,16,8,1,32,8,8,8,8,8,8,8,8,8,8,8,4,1,2,2,1,1,2,1,2,1,2,2,16,1,2,2,2,1,4,16,4,4,32,8,4]
theorem col175 : Wider.check dd175 yy175 7 plan175 := by decide +kernel
theorem good175 : Wider.Passes dd175 yy175 7 := Wider.checkSound smallD175 _ col175
theorem thin175 : Thin dd175 yy175 7 := plain good175
theorem limit175 : Wider.Avoid 11 7 Wider.hh175 := exclude Wider.agree175 Wider.cover175 thin175
#print axioms limit175
end Narrow
