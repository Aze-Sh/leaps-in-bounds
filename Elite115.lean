import ZBOut
import Tiled30
import WideScreen115
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd460 : Bucket := Wider.dd460
def yy460 : Bucket := Wider.yy460
theorem smallD460 : Wider.Small dd460 := by
  have a : dd460.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan460 : Wider.Proof := .done [4,1,4,32,32,1,1,1,3,1,1,2,16,1,16,16,16,1,1,1,64,1,1,1,1,16,1,1,16,16,16,2,16,16,16,2,32,64,16,1,1,32,2,16,16,1,4,4,4,4,4,4,4,4,4,4,4,16,4,4,4,4,4,4,16,16,16,32,4,4,32,16,16,16,32,16,32,16,4,4,4,4,4,4,4,4,16,4,16,64,4,4,4,64,4,16,64,16,64,16,32,64,64,16,32,1,16,16,32,16,16,2,16,16,8,16,16,32,16,16,16,64,64,64,16,64,16,16,32,16,16,64,1,1,32,2,8,8,8,1,8,1,8,8,8,8,8,8,8,1,8,2,2,2,1,8,1,2,2,1,2,1,1,2,1,1,32,1,2,1,1,1,1,2,2,1,1,1,1,8,64,1,2,1,1,1,1,1,1,1,1,64,2,4,4,8,8,1,4,4,4,64,2,4,4,4,4,4,8,8,8,8,4,4,4,8,8,8,8,8,4,8,16,16,32,16,64,4,4,64,64,2,8,64,8,64,8,32,64,2,2,8]
theorem col460 : Wider.check dd460 yy460 10 plan460 := by decide +kernel
theorem good460 : Wider.Passes dd460 yy460 10 := Wider.checkSound smallD460 _ col460
theorem thin460 : Thin dd460 yy460 10 := plain good460
theorem limit460 : Wider.Avoid 12 10 Wider.hh460 := exclude Wider.agree460 Wider.cover460 thin460
#print axioms limit460
def dd461 : Bucket := Wider.dd461
def yy461 : Bucket := Wider.yy461
theorem smallD461 : Wider.Small dd461 := by
  have a : dd461.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan461 : Wider.Proof := .done [2,64,1,4,8,32,32,4,4,4,1,4,12,4,4,4,4,4,1,4,4,1,4,8,4,4,1,1,1,4,4,4,4,12,4,4,4,4,4,1,4,4,4,4,1,1,1,4,32,4,4,4,4,4,1,32,4,1,4,4,4,4,4,4,1,4,4,1,32,4,4,20,4,4,4,4,4,4,4,4,32,64,2,32,32,4,32,4,4,4,4,4,4,4,16,8,2,4,4,4,4,2,4,1,3,1,1,1,1,1,1,1,2,1,1,16,1,1,1,1,1,1,32,32,32,1,64,32,2,2,2,2,32,2,32,4,4,4,4,64,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,8,1,1,1,1,1,1,32,1,1,1,1,1,1,16,32,16,1,1,16,16,16,8,64,8,32,8,16,1,8,1,1,8,1,1,1,1,1,1,4,12,8,4,4,4,8,8,1,4,8,1,8,1,1,1,8,4,1,1,1,1,1,1,8,4,8,8,1,1,1,8,8,1,32,64,32,4,8,16,8,8,4,8,8,8,8,2,8,2,1,1,2,2,2,2,2,2,2,4,32,2,4,4,16,16,1,1,1,4,8,8,8,8,16,8,8,16,16,4,4,8,8,8,8,128,8,1,4,1,4,12,8,4,12,4,8,4,12,4,8,4,4,4,4,8,8,8,64,64,1,4,4,4,4,4,4,4,1,1,16,8,8,8,8,4,4,4,4,4,4,4,64,64,16,4,4,4,4,4,4,4,4,2,4,1,16,1,1,1,1,1,1,1,16,32,64,64,1,1,1,1,1,1,1,2,2,2,2,1,2,1,1,2,16,16,8,4,4,1,1,1,8,8,16,4,4,4]
theorem col461 : Wider.check dd461 yy461 10 plan461 := by decide +kernel
theorem good461 : Wider.Passes dd461 yy461 10 := Wider.checkSound smallD461 _ col461
theorem thin461 : Thin dd461 yy461 10 := plain good461
theorem limit461 : Wider.Avoid 12 10 Wider.hh461 := exclude Wider.agree461 Wider.cover461 thin461
#print axioms limit461
def dd462 : Bucket := Wider.dd462
def yy462 : Bucket := Wider.yy462
theorem smallD462 : Wider.Small dd462 := by
  have a : dd462.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan462 : Wider.Proof := .done [2,32,1,2,4,64,4,4,4,8,8,12,8,4,8,4,8,8,4,8,8,4,8,8,8,8,8,8,8,4,4,4,4,8,8,8,8,8,8,8,8,8,8,8,8,4,16,24,16,16,8,16,16,64,8,8,8,8,16,4,8,4,8,8,4,8,4,4,4,4,16,1,3,1,1,2,2,2,1,2,2,2,3,2,2,32,2,2,2,1,2,2,2,2,2,2,1,1,3,1,1,1,1,1,2,1,64,2,2,64,1,1,32,1,1,1,1,64,18,16,64,2,2,2,16,16,2,64,16,2,2,1,2,2,2,2,2,2,2,2,1,1,2,2,64,64,64,2,32,32,32,32,32,2,32,2,2,4,4,32,16,64,32,2,2,32,2,1,1,3,1,1,2,1,1,2,1,2,2,32,1,32,32,32,32,2,8,2,2,2,2,1,1,2,1,1,1,1,1,2,1,1,1,32,32,32,32,2,32,1,2,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,1,2,64,8,8,8,2,2,64,64,64,2,64,2,1,2,8,8,4,8,32,32,16,16,16,16,1,16,16,2,32,32,16,16,16,4,16,16,4,4,1,1,1,1,2,16,16,16,1,4,32,4,4,8,8,8,8,4,4,4,4,8,4,8,1,1,4,8,8,8,8,8,8,16,1,16,16,16,16,4,2,16,6,4,32,2,2,16,4,4,16,8,16,4,4,4,16,1,4,32,1,2,16,4,2,2,2,2,1,3,1,1,1,2,1,2,2,2,2,2,1,2,2,2,2,2,1,16,1,1,1,2,2,1,1,32,1,2,1,1,1,32,1,1,1,1,1,1,1,2,2,16,32,16,16,16,1,2,16,17,1,1,1,1,16,16,16,1,16,1,2,2,16,1,32,1,32,2,2,1,1,1,1,1,2,4,1,1,1,1,1,1,1,4,4,1,16,1,1,1,1,2,2]
theorem col462 : Wider.check dd462 yy462 10 plan462 := by decide +kernel
theorem good462 : Wider.Passes dd462 yy462 10 := Wider.checkSound smallD462 _ col462
theorem thin462 : Thin dd462 yy462 10 := plain good462
theorem limit462 : Wider.Avoid 12 10 Wider.hh462 := exclude Wider.agree462 Wider.cover462 thin462
#print axioms limit462
def dd463 : Bucket := Wider.dd463
def yy463 : Bucket := Wider.yy463
theorem smallD463 : Wider.Small dd463 := by
  have a : dd463.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan463 : Wider.Proof := .done [2,2,1,1,2,16,128,16,8,8,8,8,4,128,80,16,16,16,16,64,2,64,64,64,64,16,128,4,4,64,64,16,4,8,16,2,10,2,8,2,2,8,8,8,8,4,8,4,4,64,4,32,4,2,64,4,16,8,8,2,1,3,2,1,1,1,1,1,1,1,32,1,1,1,32,2,1,1,2,32,2,32,33,1,32,32,1,1,1,1,32,32,32,32,128,32,128,32,32,32,32,32,1,16,32,32,1,1,64,4,64,32,64,64,32,32,32,32,64,16,2,8,2,16,32,16,64,16,32,1,64,1,1,1,2,4,4,4,4,4,1,2,1,1,1,32,32,1,128,1,1,2,8,8,2,2,2,2,2,2,128,4,4,4,2,8,4,4,2,1,2,1,2,2,2,1,2,4,4,16,4,128,4,8,32,32,32,32,4,4,1,4,4,4,4,4,1,4,4,4,1,4,4,16,4,16,16,16,8,4,16,8,128,8,16,8,4,4,8,4,12,4,4,4,4,8,4,4,64,8,4,64,8,8,8,8,2,8,8,8,4,2,128,128,4,4,4,4,4,4,4,4,2,4,8,1,3,1,2,1,1,1,16,1,1,1,1,32,1,1,1,1,1,1,32,32,2,1,1,1,2,2,1,1,1,1,1,1,32,1,1,1,1,32,2,8,2,1,1,1,1,4,4,64,1,32,4,32,32,1,32,16,64,64,8,64,64,128,8,64,16,64,64]
theorem col463 : Wider.check dd463 yy463 10 plan463 := by decide +kernel
theorem good463 : Wider.Passes dd463 yy463 10 := Wider.checkSound smallD463 _ col463
theorem thin463 : Thin dd463 yy463 10 := plain good463
theorem limit463 : Wider.Avoid 12 10 Wider.hh463 := exclude Wider.agree463 Wider.cover463 thin463
#print axioms limit463
end Narrow
