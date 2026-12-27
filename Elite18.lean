import ZBOut
import Tiled30
import WideScreen18
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd72 : Bucket := Wider.dd72
def yy72 : Bucket := Wider.yy72
theorem smallD72 : Wider.Small dd72 := by
  have a : dd72.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan72 : Wider.Proof := .done [1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,2,1,1,1,1,2,1,3,1,2,1,16,1,1,1,1,8,1,2,16,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,2,1,8,1,3,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,2,1,1,1,1,2,1,2,1,2,2,1,2,1,2,1,8,8,1,2,1,2,1,8,2,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,4,1,2,1,1,3,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,6,2,2,2,4,4,2,2,2,2,4,4,2,2,2,2,2,2,1,1,4,2,1,1,1,1,1,8,1,1,2,2,4,4,2,2,8,4,2,4,2,2,4,2,2,4,2,2,16,2,2,2,4,4,2,4,2,2,4,2,2,2,4,2,2,4,4,2,1,2,2,2,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,2,4,1,3,1,1,1,2,1,2,1,2,1,1,1,4,1,1,1,1,1,2,2,8,16,16,16,8,2,2,8,2,2,2,4,2,2,1,2,8,2,2,1,1,1,2,1,2,1,2,1,1,1,1,1,2,4,4,2,8,2,2,2,1,1,2,1,2,2,6,2,2,2,2,4,4,2,2,4,4,2,8,2,2,2,4,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2,18,2,2,2,2,2,2,2,2,2,2,2,4,4,8,1,2,4,2,2]
theorem col72 : Wider.check dd72 yy72 7 plan72 := by decide +kernel
theorem good72 : Wider.Passes dd72 yy72 7 := Wider.checkSound smallD72 _ col72
theorem thin72 : Thin dd72 yy72 7 := plain good72
theorem limit72 : Wider.Avoid 11 7 Wider.hh72 := exclude Wider.agree72 Wider.cover72 thin72
#print axioms limit72
def dd73 : Bucket := Wider.dd73
def yy73 : Bucket := Wider.yy73
theorem smallD73 : Wider.Small dd73 := by
  have a : dd73.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan73 : Wider.Proof := .done [1,1,1,1,1,3,1,1,1,1,1,3,2,1,2,1,1,1,1,1,1,1,3,1,1,2,1,1,2,1,2,2,2,1,1,1,1,1,1,2,2,1,2,1,1,1,1,1,1,1,4,2,3,1,2,1,1,1,1,1,1,1,2,1,2,2,2,1,3,1,1,1,1,1,1,2,2,1,3,1,1,1,1,1,8,1,1,2,1,2,2,2,2,8,1,3,1,1,1,1,3,2,1,2,1,1,1,2,10,2,2,2,2,2,8,2,2,8,2,2,1,1,1,1,1,2,2,16,2,1,2,1,2,2,1,2,2,2,2,2,2,1,1,2,2,2,2,2,1,2,2,1,2,2,2,2,2,2,2,2,2,1,1,2,2,8,1,1,1,1,2,2,2,1,2,2,1,3,1,1,2,1,2,2,1,2,1,8,2,2,1,1,8,8,8,8,4,8,2,8,2,2,1,1,1,1,2,2,2,2,8,8,8,2,8,8,2,2,2,2,2,8,2,2,2,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,2,1,2,2,1,1,2,4,1,1,2,4,4,4,2,4,1,4,1,1,1,2,2,2,8,2,8,8,8,2,2,8,4,2,8,1,1,1,1,1,4,1,2,2,2,2,2,2,2,2,2,8,2,4,4,4,8,4,4]
theorem col73 : Wider.check dd73 yy73 7 plan73 := by decide +kernel
theorem good73 : Wider.Passes dd73 yy73 7 := Wider.checkSound smallD73 _ col73
theorem thin73 : Thin dd73 yy73 7 := plain good73
theorem limit73 : Wider.Avoid 11 7 Wider.hh73 := exclude Wider.agree73 Wider.cover73 thin73
#print axioms limit73
def dd74 : Bucket := Wider.dd74
def yy74 : Bucket := Wider.yy74
theorem smallD74 : Wider.Small dd74 := by
  have a : dd74.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan74 : Wider.Proof := .done [1,3,2,1,1,1,2,10,2,2,2,2,2,1,1,1,2,1,1,1,3,1,2,1,1,1,2,1,1,1,1,1,1,1,2,1,1,2,1,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,2,2,1,1,1,2,1,1,1,1,1,2,1,2,1,1,1,1,2,1,2,2,1,1,8,2,2,1,2,1,1,1,2,1,1,1,1,1,2,2,1,1,8,1,2,1,3,2,1,1,2,1,1,1,2,1,1,1,1,1,1,1,2,8,1,2,1,1,2,1,1,2,2,1,3,1,2,2,2,2,2,2,1,1,2,2,2,8,1,1,8,1,1,1,4,4,1,1,1,8,1,1,2,1,2,1,2,1,8,1,2,8,1,1,8,8,8,8,1,1,8,8,8,2,8,2,2,8,2,2,8,8,1,1,1,2,2,1,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,1,1,1,2,1,1,1,2,1,1,1,2,1,2,1,1,1,4,1,4,1,2,2,1,2,8,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,2,1,3,2,2,1,2,2,2,1,1,2,2,2,8,8,8,1,2,1,2,1,1,2,1,8,1,1,1,1,1,1,1,2,2,2,1,3,1,1,1,1,1,2,1,1,1,1,1,1,4,4,4,4,4,4,1,1,4,2,1,1]
theorem col74 : Wider.check dd74 yy74 7 plan74 := by decide +kernel
theorem good74 : Wider.Passes dd74 yy74 7 := Wider.checkSound smallD74 _ col74
theorem thin74 : Thin dd74 yy74 7 := plain good74
theorem limit74 : Wider.Avoid 11 7 Wider.hh74 := exclude Wider.agree74 Wider.cover74 thin74
#print axioms limit74
def dd75 : Bucket := Wider.dd75
def yy75 : Bucket := Wider.yy75
theorem smallD75 : Wider.Small dd75 := by
  have a : dd75.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan75 : Wider.Proof := .done [2,10,2,2,2,2,8,9,1,1,1,1,1,2,1,2,3,1,1,1,1,1,1,1,1,8,1,1,1,2,1,1,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,8,1,8,1,1,1,2,2,2,1,8,1,1,1,1,1,2,2,2,1,2,1,9,1,1,1,1,1,1,1,1,1,2,1,1,4,1,2,2,8,8,2,1,1,1,1,2,2,8,8,1,1,2,2,2,2,2,2,2,2,1,2,1,8,1,8,1,1,1,1,2,1,1,1,1,1,1,4,1,2,2,2,1,1,1,2,4,2,2,2,2,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4]
theorem col75 : Wider.check dd75 yy75 7 plan75 := by decide +kernel
theorem good75 : Wider.Passes dd75 yy75 7 := Wider.checkSound smallD75 _ col75
theorem thin75 : Thin dd75 yy75 7 := plain good75
theorem limit75 : Wider.Avoid 11 7 Wider.hh75 := exclude Wider.agree75 Wider.cover75 thin75
#print axioms limit75
end Narrow
