import ZBOut
import Tiled30
import WideScreen44
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd176 : Bucket := Wider.dd176
def yy176 : Bucket := Wider.yy176
theorem smallD176 : Wider.Small dd176 := by
  have a : dd176.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan176 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,2,2,1,1,1,1,2,1,3,1,2,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,4,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,1,2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,4,4,2,2,3,1,1,1,1,1,1,1,1,2,1,1,2,2,2,2,1,2,1,1,1,1,1,1,4,4,4,2,1,1,2,1,4,1,1,2,1,4,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,8,1,1,1,1,8,8,2,2,2,4,1,2,2,2,2,8,1,2,1,2,1,1,1,2,1,2,8,8,8,8]
theorem col176 : Wider.check dd176 yy176 7 plan176 := by decide +kernel
theorem good176 : Wider.Passes dd176 yy176 7 := Wider.checkSound smallD176 _ col176
theorem thin176 : Thin dd176 yy176 7 := plain good176
theorem limit176 : Wider.Avoid 11 7 Wider.hh176 := exclude Wider.agree176 Wider.cover176 thin176
#print axioms limit176
def dd177 : Bucket := Wider.dd177
def yy177 : Bucket := Wider.yy177
theorem smallD177 : Wider.Small dd177 := by
  have a : dd177.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan177 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,2,1,2,1,1,8,8,8,8,8,8,8,8,8,8]
theorem col177 : Wider.check dd177 yy177 7 plan177 := by decide +kernel
theorem good177 : Wider.Passes dd177 yy177 7 := Wider.checkSound smallD177 _ col177
theorem thin177 : Thin dd177 yy177 7 := plain good177
theorem limit177 : Wider.Avoid 11 7 Wider.hh177 := exclude Wider.agree177 Wider.cover177 thin177
#print axioms limit177
def dd178 : Bucket := Wider.dd178
def yy178 : Bucket := Wider.yy178
theorem smallD178 : Wider.Small dd178 := by
  have a : dd178.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan178 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,2,2,2,1,1,1,1,3,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,2,1,2,1,2,2,1,2,1,1,1,1,1,2,1,1,1,4,1,1,1,1,4,2,2,1,2,4,2,2,2,2,2,2,1,8,8,8,1,1,1,1,1,2,1]
theorem col178 : Wider.check dd178 yy178 7 plan178 := by decide +kernel
theorem good178 : Wider.Passes dd178 yy178 7 := Wider.checkSound smallD178 _ col178
theorem thin178 : Thin dd178 yy178 7 := plain good178
theorem limit178 : Wider.Avoid 11 7 Wider.hh178 := exclude Wider.agree178 Wider.cover178 thin178
#print axioms limit178
def dd179 : Bucket := Wider.dd179
def yy179 : Bucket := Wider.yy179
theorem smallD179 : Wider.Small dd179 := by
  have a : dd179.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan179 : Wider.Proof := .done [1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,2,2,2,1,1,1,2,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,4,4,4,2,1,1,2,4,4,1,4,1,2,2,4,4,4,1,1,2,2,4,4,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1]
theorem col179 : Wider.check dd179 yy179 7 plan179 := by decide +kernel
theorem good179 : Wider.Passes dd179 yy179 7 := Wider.checkSound smallD179 _ col179
theorem thin179 : Thin dd179 yy179 7 := plain good179
theorem limit179 : Wider.Avoid 11 7 Wider.hh179 := exclude Wider.agree179 Wider.cover179 thin179
#print axioms limit179
end Narrow
