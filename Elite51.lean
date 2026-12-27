import ZBOut
import Tiled30
import WideScreen51
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd204 : Bucket := Wider.dd204
def yy204 : Bucket := Wider.yy204
theorem smallD204 : Wider.Small dd204 := by
  have a : dd204.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan204 : Wider.Proof := .done [1,1,1,1,1,1,4,1,1,1,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,4,4,1,4,8,1,1,1,1,8,1,1,2,2,2,1,32,16,1,1,1,16,4,4,4,4,4,4,32,1,16,1,32,32,32,1,1,32,32,2,2,2,1,32,3,1,1,2,2,1,1,32,2,32,2,1,4,2,32,1,4,4,4,2,8,8,4,32,16,4,4,4,4,2,1,1,16,2,3,1,2,2,2,1,1,2,2,1,8,2,16,1,1,16,8,2,1,4,2,16,16,8,16,16,8,8,8,8,8,8,8,2,2,16,2,2,16,16,4,2,1,2,1,1,8,8,16,2,2,1,1,2,2,32,1,32,8,2,2,2,2,16,2,2,2,2,2,16,16,16,16,4,16,4,16,16,16,4,16,16,16,16,16,8]
theorem col204 : Wider.check dd204 yy204 7 plan204 := by decide +kernel
theorem good204 : Wider.Passes dd204 yy204 7 := Wider.checkSound smallD204 _ col204
theorem thin204 : Thin dd204 yy204 7 := plain good204
theorem limit204 : Wider.Avoid 11 7 Wider.hh204 := exclude Wider.agree204 Wider.cover204 thin204
#print axioms limit204
def dd205 : Bucket := Wider.dd205
def yy205 : Bucket := Wider.yy205
theorem smallD205 : Wider.Small dd205 := by
  have a : dd205.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan205 : Wider.Proof := .done [4,4,4,2,4,4,4,4,8,2,2,2,2,4,2,2,4,4,1,4,1,1,4,1,1,16,4,4,4,4,4,1,1,1,1,4,4,4,1,2,8,4,4,1,2,4,2,2,1,2,1,1,4,4,1,4,4,4,1,2,16,8,8,4,1,4,4,1,2,2,8,8,2,2,2,8,2,2,8,8,8,8,8,8,8,8,2,1,8,2,2,1,1,1,8,16,2,1,1,4,2,1,8,8,8,2,3,2,1,2,2,2,2,1,1,1,8,8,2,8,2,8,8,2,8,8,2,1]
theorem col205 : Wider.check dd205 yy205 7 plan205 := by decide +kernel
theorem good205 : Wider.Passes dd205 yy205 7 := Wider.checkSound smallD205 _ col205
theorem thin205 : Thin dd205 yy205 7 := plain good205
theorem limit205 : Wider.Avoid 11 7 Wider.hh205 := exclude Wider.agree205 Wider.cover205 thin205
#print axioms limit205
def dd206 : Bucket := Wider.dd206
def yy206 : Bucket := Wider.yy206
theorem smallD206 : Wider.Small dd206 := by
  have a : dd206.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan206 : Wider.Proof := .done [8,16,8,8,1,1,1,16,1,16,1,3,1,1,2,1,16,1,1,1,8,8,2,1,1,2,16,8,8,8,8,2,8,8,4,4,8,2,1,1,1,8,1,4,8,2,16,2,1,3,2,2,1,1,2,2,2,1,1,1,1,1,8,8,8,8,8,8,8,8,8,8,1,8,2,1,1,1,1,1,2,2,2,1,2,16,1,1,1,1,16,2,2,2,4,16,16,16,4,4,1,4,1,1,2,2,1,1,8,8,2,8,8,4,8,4,8,8,2,1,1,1,2,1,1,2,1,2,1,1,4,4,4,1,1,2,1,2,2,8,8,16,16,2,2,2,2,16,1,4,2,1,2,2,1,1,3,1,2,1,2,1,1,1,2,2,1,1,2,2,2,2,2,2,2,4,4,4,4,16,4,4,1,4,2,2,16,2,4,2,4]
theorem col206 : Wider.check dd206 yy206 7 plan206 := by decide +kernel
theorem good206 : Wider.Passes dd206 yy206 7 := Wider.checkSound smallD206 _ col206
theorem thin206 : Thin dd206 yy206 7 := plain good206
theorem limit206 : Wider.Avoid 11 7 Wider.hh206 := exclude Wider.agree206 Wider.cover206 thin206
#print axioms limit206
def dd207 : Bucket := Wider.dd207
def yy207 : Bucket := Wider.yy207
theorem smallD207 : Wider.Small dd207 := by
  have a : dd207.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan207 : Wider.Proof := .done [2,2,2,8,2,2,2,2,8,2,32,2,8,32,2,3,34,1,2,1,3,2,2,1,2,1,2,1,2,1,32,32,32,1,32,32,1,1,32,1,2,1,16,8,8,1,1,4,1,1,1,8,2,2,2,8,2,4,2,8,2,2,2,1,2,1,2,1,1,64,1,32,1,2,32,8,1,8,1,32,32,64,32,32,32,32,16,32,8,2,2,32,32,2,8,1,2,2,8,2,10,2,2,8,2,8,8,8,2,8,2,32,2,2,2,64,8,8,1,1,8,8,8,8,2,8,8,8,8,8,8,8,32,8,1,1,1,32,32,2,3,2,1,1,1,1,2,2,4,1,8,4,16,8,1,2,16,4,8,4,1,32,1,16,64,1,16,8,16,1,1,1,4,8,8,8,8,8,4,8,1,8,8,32,4,8,8,8,2,2,2,2,2,2,2,2,1,1,2,2,1,32,1,2,2,2,2,2,64,4,4,1,16,1,4,4,1,1,1,1,16,16,16,4,2,2,1,16,1,1,1,64,4,4,4,4,4,4,4,4,4,1,16,16,1,2,1,4,2,16,2,2,4,1,2,4,4,16,16,2,4,1,1,16,4,1,4,4,4,1,1,1,4,4,16]
theorem col207 : Wider.check dd207 yy207 7 plan207 := by decide +kernel
theorem good207 : Wider.Passes dd207 yy207 7 := Wider.checkSound smallD207 _ col207
theorem thin207 : Thin dd207 yy207 7 := plain good207
theorem limit207 : Wider.Avoid 11 7 Wider.hh207 := exclude Wider.agree207 Wider.cover207 thin207
#print axioms limit207
end Narrow
