import ZBOut
import Tiled30
import WideScreen15
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd60 : Bucket := Wider.dd60
def yy60 : Bucket := Wider.yy60
theorem smallD60 : Wider.Small dd60 := by
  have a : dd60.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan60 : Wider.Proof := .done [2,3,1,1,1,1,3,7,3,1,3,2,2,3,1,1,1,3,1,1,1,2,3,2,1,4,1,1,1,1,3,2,1,1,1,3,2,1,1,1,1,2,2,1,3,16,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,3,2,1,16,2,2,3,2,2,2,1,2,2,2,2,2,2,2,1,3,2,2,1,1,2,1,1,2,1,1,16,16,1,1,1,16,1,2,3,1,1,16,2,1,4,2,2,1,1,1,1,1,16,1,2,2,2,1,32,1,1,2,3,4,1,1,1,2,4,20,4,4,4,4,16,1,1,4,1,1,1,1,1,1,16,4,1,1,16,4,1,1,1,1,2,2,2,2,2,4,1,1,2,2,2,16,1,1,2,2,2,1,2,2,2,1,16,16,1,16,4,2,16,16,1,1,1,1,1,2,1,1,4,2,2,16,2,1,32,16,16,2,16,8,8,1,8,2,2,3,2,2,1,4,2,16,4,2,2,2,16,1,1,1,16,16,4,4,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,4,2,2,1,3,1,1,32,16,32,16,16,2,1,8,2,16,8,16,16,1,1,2,2,2,2,2,4,2,2,2,2,2,2,2,2,3,2,1,2,2,8,2,2,2,2,2,2,2,16,2,8,8,2,32,32,4,16,2,1,1,4,1,1,1,2,1,8,2,2,1,1,1,2,2,2,2,2,2,2,8,8,8,8,4,4,4,4,4,8,4,8,8,2,8,4,2,4,4,2,2,2,2,2,16,8,8,8,2,32,1,1,1,3,1,1,4,1,4,16,4,1,16,16,1,1,1,1,1,1,16,1,1,1,1,1,1,1,4,1,1,1,8,8,1,1,2,2,2,2,1,1,1,16,16,16,1,16,16,16,16,4,1,32,1,1,1,1,1,1,8,1,1,32,16,16,16,1,32,9,1,1,1,1,8,1,1,1,1,1,1,16,8,2,2,2,2,2,2,1,3,1,2,32,1,32,16,16,1,1,32,2,2,8,8,1,32,16,4,16,1,1,16,1,1,1,1,1,1,1,8,8,4,8,4,8,8,4,4,4,4,8,8,1,8,1,4,4,2,2,4,8,1,1,1,8,1,1,1,4,2,2,2,2,2,1,16,8,1,1,1,16,1,1,2,2,16,2,2,1,16,16,16,16,16,9,1,1,16,1,16,1,8,16,1,8,8,16,16,1,8,1,1,1,16,2,8,16,8,1,4,2,32,8,2,16,16,2,8,1,1,32,16,16,16,32,4,8,8,8,8,2,2,10,2,32,2,2,2,8,2,2,2,2,2,16,2,2,2,2,2,2,8,8,1,16,16,2,2,8,2,8,2,2,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,1,4,1,8,1,2,2,1,8]
theorem col60 : Wider.check dd60 yy60 7 plan60 := by decide +kernel
theorem good60 : Wider.Passes dd60 yy60 7 := Wider.checkSound smallD60 _ col60
theorem thin60 : Thin dd60 yy60 7 := plain good60
theorem limit60 : Wider.Avoid 11 7 Wider.hh60 := exclude Wider.agree60 Wider.cover60 thin60
#print axioms limit60
def dd61 : Bucket := Wider.dd61
def yy61 : Bucket := Wider.yy61
theorem smallD61 : Wider.Small dd61 := by
  have a : dd61.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan61 : Wider.Proof := .done [1,2,32,32,2,16,4,2,32,16,2,4,32,32,16,16,2,2,2,2,8,32,32,16,16,16,32,2,2,16,16,2,64,2,8,2,8,16,32,16,16,32,4,32,32,32,2,4,1,1,4,32,4,16,32,32,2,2,3,2,2,2,1,1,2,2,1,2,2,1,2,2,2,32,32,2,2,32,32,32,32,2,32,32,2,1,1,32,32,2,8,2,2,2,1,32,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,4,32,32,4,16,8,4,16,16,16,4,1,8,4,8,16,16,16,16,8,24,8,8,8,8,8,16,8,8,16,8,8,8,8,16,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,16,16,16,8,16,16,16,16,16,16,16,16,16,16,1,16,2,8,8,8,8,8,8,16,16,2,8,4,4,4,1,1,1,1,1,1,1,1,4,4,4,4,32,32,4,8,1,1,1,16,16,4,4,1,1,1,1,1,1,1,1,4,1,4,1,16,16,2,16,32,2,32,16,2,1,1,16,4,8,8,1,2,64,2,8,8,1,8,16,8,1,2,2]
theorem col61 : Wider.check dd61 yy61 7 plan61 := by decide +kernel
theorem good61 : Wider.Passes dd61 yy61 7 := Wider.checkSound smallD61 _ col61
theorem thin61 : Thin dd61 yy61 7 := plain good61
theorem limit61 : Wider.Avoid 11 7 Wider.hh61 := exclude Wider.agree61 Wider.cover61 thin61
#print axioms limit61
def dd62 : Bucket := Wider.dd62
def yy62 : Bucket := Wider.yy62
theorem smallD62 : Wider.Small dd62 := by
  have a : dd62.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan62 : Wider.Proof := .done [1,1,16,4,1,1,16,16,16,1,16,16,1,4,16,4,8,8,4,16,4,32,1,1,4,8,8,1,1,2,1,1,1,1,1,1,1,8,2,8,4,2,2,8,8,64,64,16,16,4,8,2,4,2,4,16,3,2,2,16,1,1,16,1,1,16,16,1,1,16,16,2,1,16,16,2,16,1,16,16,16,2,32,16,16,2,2,2,16,2,16,16,16,16,16,16,16,16,16,16,16,16,16,16,4,16,16,1,1,64,16,2,32,1,8,8,8,8,8,8,8,8,32,2,4,4,4,2,2,2,2,8,2,2,2,4,4,32,16,4,32,32,64,16,4,4,8,8,4,8,4,8,8,4,4,32,8,32,16,1,16,1,16,16,1,16,8,1,8,2,8,16,16,1]
theorem col62 : Wider.check dd62 yy62 7 plan62 := by decide +kernel
theorem good62 : Wider.Passes dd62 yy62 7 := Wider.checkSound smallD62 _ col62
theorem thin62 : Thin dd62 yy62 7 := plain good62
theorem limit62 : Wider.Avoid 11 7 Wider.hh62 := exclude Wider.agree62 Wider.cover62 thin62
#print axioms limit62
def dd63 : Bucket := Wider.dd63
def yy63 : Bucket := Wider.yy63
theorem smallD63 : Wider.Small dd63 := by
  have a : dd63.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan63 : Wider.Proof := .done [32,16,2,2,16,2,16,4,4,16,16,2,2,2,16,16,8,16,8,8,4,8,4,1,2,4,1,16,1,8,16,8,4,4,8,8,8,16,4,16,16,4,4,4,1,4,4,4,1,8,4,16,4,4,4,4,4,4,4,1,1,2,8,2,2,2,2,8,8,8,32,1,2,2,2,2,2,2,2,8,8,8,8,16,32,16,8,2,8,1,32,4,1,1,1,1,1,1,1,4,1,1,8,1,1,1,1,1,8,1,1,1,1,1,8,8,4,16,2,16]
theorem col63 : Wider.check dd63 yy63 7 plan63 := by decide +kernel
theorem good63 : Wider.Passes dd63 yy63 7 := Wider.checkSound smallD63 _ col63
theorem thin63 : Thin dd63 yy63 7 := plain good63
theorem limit63 : Wider.Avoid 11 7 Wider.hh63 := exclude Wider.agree63 Wider.cover63 thin63
#print axioms limit63
end Narrow
