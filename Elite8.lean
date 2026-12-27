import ZBOut
import Tiled30
import WideScreen8
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd32 : Bucket := Wider.dd32
def yy32 : Bucket := Wider.yy32
theorem smallD32 : Wider.Small dd32 := by
  have a : dd32.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan32 : Wider.Proof := .done [1,2,8,2,1,1,1,8,1,8,4,8,2,2,2,2,2,2,1,1,1,8,8,1,1,8,8,8,4,4,2,2,2,16,2,2,2,2,2,2,2,16,16,4,16,16,1,8,4,4,16,16,4,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,8,4,2,3,2,2,2,1,1,2,2,1,2,1,1,1,2,2,8,4,2,1,1,8,16,4]
theorem col32 : Wider.check dd32 yy32 7 plan32 := by decide +kernel
theorem good32 : Wider.Passes dd32 yy32 7 := Wider.checkSound smallD32 _ col32
theorem thin32 : Thin dd32 yy32 7 := plain good32
theorem limit32 : Wider.Avoid 11 7 Wider.hh32 := exclude Wider.agree32 Wider.cover32 thin32
#print axioms limit32
def dd33 : Bucket := Wider.dd33
def yy33 : Bucket := Wider.yy33
theorem smallD33 : Wider.Small dd33 := by
  have a : dd33.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan33 : Wider.Proof := .done [2,2,2,1,1,1,1,1,1,1,2,2,1,16,2,1,1,2,2,2,2,1,2,1,1,1,3,1,1,1,1,2,2,2,2,2,1,2,2,2,2,1,1,1,16,2,2,2,2,16,16,1,2,2,2,2,2,1,2,2,1,1,1,1,1,2,2,2,2,2,4,1,1,4,4,8,8,8,8,1,1,1,1,1,1,1,1,1,17,1,1,1,16,1,1,16,16,1,16,16,16,16,16,8,2,16,1,8,16,8,2,1,8,4,4,1,4,2,16,2,2,2,2,2,16,8,16,8,16,16,16,16,16,16,16,8,16,16,16,8,16,8,4,4,8,4,4,4,16,1,2,8,8,32,8,8,8]
theorem col33 : Wider.check dd33 yy33 7 plan33 := by decide +kernel
theorem good33 : Wider.Passes dd33 yy33 7 := Wider.checkSound smallD33 _ col33
theorem thin33 : Thin dd33 yy33 7 := plain good33
theorem limit33 : Wider.Avoid 11 7 Wider.hh33 := exclude Wider.agree33 Wider.cover33 thin33
#print axioms limit33
def dd34 : Bucket := Wider.dd34
def yy34 : Bucket := Wider.yy34
theorem smallD34 : Wider.Small dd34 := by
  have a : dd34.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan34 : Wider.Proof := .done [8,1,1,8,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,1,8,4,8,8,8,4,4,8,8,8,8,8,8,8,16,4,16,16,16,16,16,16,8,16,8,8,8,16,16,16,8,8,8,8,16,16,8,16,8,8,16,8,2,4,8,8,8,2,4,8,1,8,1,8,1,1,3,1,1,1,8,1,1,16,1,1,8,1,16,8,1,2,16,2,16,16,2,8,8,16,16,16,16,1,1,1,1,16,1,4,1,4,8,1,1,2,8,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,4,16,4,1,1,1,1,1,1,1,1,16,1,1,1,16,16,16,1,1,16,1,1,4,2,2,4,1,1,2,2,1,2,16,1,4,4,1,1,16,1,16,1,1]
theorem col34 : Wider.check dd34 yy34 7 plan34 := by decide +kernel
theorem good34 : Wider.Passes dd34 yy34 7 := Wider.checkSound smallD34 _ col34
theorem thin34 : Thin dd34 yy34 7 := plain good34
theorem limit34 : Wider.Avoid 11 7 Wider.hh34 := exclude Wider.agree34 Wider.cover34 thin34
#print axioms limit34
def dd35 : Bucket := Wider.dd35
def yy35 : Bucket := Wider.yy35
theorem smallD35 : Wider.Small dd35 := by
  have a : dd35.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan35 : Wider.Proof := .done [2,2,2,2,8,2,2,16,16,1,8,8,1,1,1,2,2,2,2,2,16,16,32,32,32,16,32,2,8,2,8,1,1,1,8,2,1,2,2,1,1,1,1,3,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,2,16,1,2,16,1,2,2,16,1,1,8,8,8,1,1,1,8,8,8,1,1,32,1,1,1,1,1,1,2,16,32,32,32,2,16,16,1,8,8,8,1,1,2,1,1,1,16,16,32,16,2,2,1,32,2,2,8,8,32,8,1,1,8,8,8,8,1,8,2,1,32,1,1,1,8,1,1,1,1,2,1,2,1,32,32,8,8,2,2,1,1,1,1,1,1,64,2,2,1,2,1,1,2,1,1,32,4,8,8,8,8,4,16,16,8,16,2,8,32,8,1,8,16,16,16,4,16,1,2,1,2,16,16,16,16,16,16,16,2,16,16,2,2,2,2,2,16,2,16,4,32,32,1,8,8,8,2,2,1,8,4,4,4,4,4,4,4,4,4,1,8,8,1,16,16,1,4,8,1,8]
theorem col35 : Wider.check dd35 yy35 7 plan35 := by decide +kernel
theorem good35 : Wider.Passes dd35 yy35 7 := Wider.checkSound smallD35 _ col35
theorem thin35 : Thin dd35 yy35 7 := plain good35
theorem limit35 : Wider.Avoid 11 7 Wider.hh35 := exclude Wider.agree35 Wider.cover35 thin35
#print axioms limit35
end Narrow
