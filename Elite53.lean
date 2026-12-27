import ZBOut
import Tiled30
import WideScreen53
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd212 : Bucket := Wider.dd212
def yy212 : Bucket := Wider.yy212
theorem smallD212 : Wider.Small dd212 := by
  have a : dd212.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan212 : Wider.Proof := .done [2,2,2,18,2,2,2,2,2,2,2,2,2,2,2,2,16,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,3,1,2,1,1,1,2,1,32,2,1,2,2,2,2,2,8,2,2,32,8,2,8,8,1,32,8,2,2,2,2,18,16,16,2,32,2,2,16,2,2,2,2,2,32,2,16,16,32,2,16,16,8,16,16,1,16,32,32,32,32,32,1,8,8,64,1,2,16,1,2,2,2,16,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,1,2,16,8,8,8,1,1,1,2,8,4,2,2,8,8,2,2,1,1,4,8,8,1,2,1,4,4,2,2,4,4,8,2,4,1,4,4,8,8,4,4,1,4,4,4,4,1,4]
theorem col212 : Wider.check dd212 yy212 7 plan212 := by decide +kernel
theorem good212 : Wider.Passes dd212 yy212 7 := Wider.checkSound smallD212 _ col212
theorem thin212 : Thin dd212 yy212 7 := plain good212
theorem limit212 : Wider.Avoid 11 7 Wider.hh212 := exclude Wider.agree212 Wider.cover212 thin212
#print axioms limit212
def dd213 : Bucket := Wider.dd213
def yy213 : Bucket := Wider.yy213
theorem smallD213 : Wider.Small dd213 := by
  have a : dd213.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan213 : Wider.Proof := .done [2,64,2,2,2,32,1,3,1,2,2,2,2,2,2,1,1,2,1,3,1,1,16,16,16,16,16,2,2,32,2,1,2,32,32,16,2,2,64,2,2,18,2,2,2,32,32,32,32,32,16,2,2,2,2,2,32,2,8,2,2,16,16,16,10,2,2,2,2,2,32,2,2,2,16,16,16,16,2,2,16,2,2,2,2,8,2,8,2,16,2,16,16,16,16,8,32,2,32,32,32,2,2,16,2,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,16,32,32,1,1,1,2,1,1,1,1,1,1,1,1,64,1,1,1,1,1,64,1,1,1,16,1,1,32,1,1,2,8,3,1,1,1,1,1,16,1,1,2,1,2,1,32,1,1,1,1,16,1,4,4,12,4,8,8,4,4,4,4,4,2,8,16,8,4,1,8,2,16,16,8,4,8,4,4,64,8,1,16,32,4,4,4,16,4,4,32,1,1,1,16,64,16,16,16,1,16,8,4,2,8,8,8,8,16,8,32,16,4,8,2,8,4,8,2,16,16,16,16,16,16,16,8,8,16,8,8,24,8,16,8,8,8,16,32,8,8,16,16,16,8,16,8,16,16,16,16,32,16,16,16,16,16,16,32,16,16,16,16,16,8,8,16,8,4,16,16,16,16,16,8,8,16,8,4,16,4,1,1,1,1,16,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,4,1,16,1,1,1,1,1,1,1,1,1,16,1,16,16,16,1,16,4,4,4,4,8,4,4,4,16,8,4,1,4,1,4,4,4,8,4,4,1,4,4,8,12,8,4,4,4,4,4,4,4,4,1,4,4,4,4,4]
theorem col213 : Wider.check dd213 yy213 7 plan213 := by decide +kernel
theorem good213 : Wider.Passes dd213 yy213 7 := Wider.checkSound smallD213 _ col213
theorem thin213 : Thin dd213 yy213 7 := plain good213
theorem limit213 : Wider.Avoid 11 7 Wider.hh213 := exclude Wider.agree213 Wider.cover213 thin213
#print axioms limit213
def dd214 : Bucket := Wider.dd214
def yy214 : Bucket := Wider.yy214
theorem smallD214 : Wider.Small dd214 := by
  have a : dd214.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan214 : Wider.Proof := .done [32,32,2,2,4,4,4,4,4,4,4,4,4,4,4,32,2,32,2,34,2,2,2,2,2,2,2,2,4,32,2,2,1,1,2,2,4,4,4,32,32,4,16,17,1,1,16,16,16,1,1,16,16,4,32,32,4,16,16,4,4,1,16,16,4,1,32,32,4,1,32,2,2,4,36,32,4,32,4,4,4,32,4,32,4,32,1,1,4,16,16,16,16,16,16,8,16,2,2,2,2,16,16,1,2,1,16,2,1,32,16,16,1,32,96,64,32,32,32,32,8,64,64,16,4,64,2,32,32,32,32,32,32,4,32,32,1,32,64,4,4,4,4,32,32,16,16,4,4,32,64,32,64,32,2,4,4,1,2,8,2,10,2,2,2,2,2,8,2,8,2,2,4,8,4,2,2,2,2,4,4,2,8,4,4,4,2,2,2,16,16,1,1,1,2,2,2,2,4,32,1,2,1,2,4,2,2,2,8,2,2,2,2,4,16,4,4,1,4,1,3,1,2,1,1,1,2,32,2,2,2,2,2,2,1,32,1,32,1,8,2,8,8,2,8,8,8,2,8,2,8,2,8,2,8,8,1,1,8,32,2,1,64,2]
theorem col214 : Wider.check dd214 yy214 10 plan214 := by decide +kernel
theorem good214 : Wider.Passes dd214 yy214 10 := Wider.checkSound smallD214 _ col214
theorem thin214 : Thin dd214 yy214 10 := plain good214
theorem limit214 : Wider.Avoid 12 10 Wider.hh214 := exclude Wider.agree214 Wider.cover214 thin214
#print axioms limit214
def dd215 : Bucket := Wider.dd215
def yy215 : Bucket := Wider.yy215
theorem smallD215 : Wider.Small dd215 := by
  have a : dd215.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan215 : Wider.Proof := .done [1,1,1,1,1,1,1,32,1,1,1,16,32,1,32,32,1,1,2,34,7,3,2,3,1,2,3,1,1,2,3,1,1,1,2,3,2,1,1,1,1,1,32,17,16,1,1,1,1,16,1,2,3,1,1,1,1,1,1,1,1,1,1,2,3,1,1,2,1,1,32,32,2,1,1,16,16,16,2,3,1,1,1,1,16,16,1,1,32,1,1,32,1,1,2,3,1,1,1,1,2,1,2,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,32,1,1,1,32,16,32,17,16,1,32,1,1,16,1,64,2,1,1,32,1,32,32,32,2,64,2,32,2,2,2,32,32,2,64,128,2,1,4,4,4,4,4,4,1,1,1,4,1,4,4,32,32,32,32,32,4,16,16,32,2,3,2,1,32,1,1,16,32,1,8,1,32,1,32,32,32,32,32,16,32,32,1,1,1,32,2,32,2,32,1,2,8,2,2,4,32,16,16,1,1,8,8,8,2,8,8,16,16,8,32,16,1,4,4,12,4,4,4,8,4,4,4,4,8,8,16,16,4,4,8,16,16,4,2,2,1,2,2,2,2,2,10,2,2,2,2,8,2,2,2,2,2,2,2,16,2,2,34,2,2,2,2,2,2,2,4,2,16,64,8,2,2,1,2,2,8,2,16,2,2,16,16,8,2,2,16,4,16,32,64,32,8,16,4,8,4,2,4,16,16,2,16,8,2,2,2,1,2,3,1,1,2,1,1,16,2,1,1,2,2,1,2,1,1,1,1,1,1,2,2,16,16,16,2,2,2,2,16,2,8,8,2,4,16,2,8,64,2,2,16,8,4,4,4,4,8,24,8,8,8,8,8,8,8,8,8,4,8,4,8,4,4,4,8,8,8,8,8,64,32,4,4,8,8,4,4,8,4,8,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8]
theorem col215 : Wider.check dd215 yy215 10 plan215 := by decide +kernel
theorem good215 : Wider.Passes dd215 yy215 10 := Wider.checkSound smallD215 _ col215
theorem thin215 : Thin dd215 yy215 10 := plain good215
theorem limit215 : Wider.Avoid 12 10 Wider.hh215 := exclude Wider.agree215 Wider.cover215 thin215
#print axioms limit215
end Narrow
