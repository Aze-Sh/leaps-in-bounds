import ZBOut
import Tiled30
import WideScreen14
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd56 : Bucket := Wider.dd56
def yy56 : Bucket := Wider.yy56
theorem smallD56 : Wider.Small dd56 := by
  have a : dd56.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan56 : Wider.Proof := .done [1,1,3,1,1,1,1,1,2,2,8,2,2,2,2,2,2,1,8,1,2,2,2,4,2,1,8,8,4,2,2,2,2,8,1,1,2,1,4,1,1,8,8,1,2,2,16,8,8,8,2,2,2,8,8,8,2,4,1,1,1,2,4,1,16,2,1,2,8,2,2,8,1,2,8,8,16,8,8,8,1,8,1,8,8,8,8,1,1,8,1,3,8,8,1,1,1,1,1,2,2,1,1,2,2,1,1,1,2,2,2,4,4,4,4,8,8,4,2,1,1,1,4,4,8,16,8,16,16,1,8,1,1,1,1,1,1,1,8,4,8,8,1,1,1,1,1,1,8,16,8,4,1,1,4,1,1,1,16,1,8,8,1,1,1,16,2,1,2,2,8,2,2,2,2,2,2,2,2,1,1,2,2,2,1,2,2,2,2,3,2,2,2,1,1,1,2,2,1,1,2,2,1,8,2,1,2,1,2,2,3,1,2,2,2,2,2,2,2,1,2,16,1,16,2,1,2,2,4,4,1,1,1,2,2,1,1,1,2,2,1,8,1,2,1,1,2,1,1,16,1,2,1,2,1,2,2,2,8,2,2,1,2,1,1,16,1,3,1,2,16,1,1,1,2,2,2,16,2,2,4,4,2,1,2,16,1,16,16,2,16,1,2,2,1,16,16,16,1,8,1,1,3,2,1,2,1,1,1,16,1,2,1,1,4,4,4,4,4,4,4,2,4,1,1,1]
theorem col56 : Wider.check dd56 yy56 7 plan56 := by decide +kernel
theorem good56 : Wider.Passes dd56 yy56 7 := Wider.checkSound smallD56 _ col56
theorem thin56 : Thin dd56 yy56 7 := plain good56
theorem limit56 : Wider.Avoid 11 7 Wider.hh56 := exclude Wider.agree56 Wider.cover56 thin56
#print axioms limit56
def dd57 : Bucket := Wider.dd57
def yy57 : Bucket := Wider.yy57
theorem smallD57 : Wider.Small dd57 := by
  have a : dd57.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan57 : Wider.Proof := .done [1,1,3,1,2,1,1,1,2,2,1,8,1,1,1,1,1,2,2,1,1,1,9,1,1,1,1,8,8,1,8,8,1,8,8,8,8,8,8,8,8,1,1,1,1,8,2,1,1,2,1,8,8,8,1,2,2,2,2,2,2,2,1,2,1,1,8,8,2,2,2,2,1,1,1,16,1,1,1,2,2,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,1,1,1,2,1,4,4,1,4,1,4,8,8,8,2,2,1,1,1,8,4,8,1,1,1,2,16,1,2,8,2,2,16,16,16,16,8,2,2,2,8,2,2,2,2,8,1,1,1,1,2,8,2,2,2,2,1,4,4,4,4,8,2,8,8,2,8,8,8,16,2,8,2,2,2,8,8,8,2,8,8,2,8,8,2,2,2,2,8,8,8,4,1,2,2,8,2,2,16,2,2,2,8,8,8,8,1,1,8,8,1,8,8,1,2,8,8,8,8,8,24,8,16,8,8,8,8,8,8,8,8,8,8,8,2,2,2,8,2,8,2,8,8,1,1,2,1,4,1,1,1,1,2,1,8,1,1,1,1,1,16,16,2,8,8,2,1,2,1,1,4,4,4,4,4,4,4,4,4,4,4,8,8,4,8,4]
theorem col57 : Wider.check dd57 yy57 7 plan57 := by decide +kernel
theorem good57 : Wider.Passes dd57 yy57 7 := Wider.checkSound smallD57 _ col57
theorem thin57 : Thin dd57 yy57 7 := plain good57
theorem limit57 : Wider.Avoid 11 7 Wider.hh57 := exclude Wider.agree57 Wider.cover57 thin57
#print axioms limit57
def dd58 : Bucket := Wider.dd58
def yy58 : Bucket := Wider.yy58
theorem smallD58 : Wider.Small dd58 := by
  have a : dd58.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan58 : Wider.Proof := .done [1,3,2,1,1,1,3,7,3,1,3,1,2,3,1,1,1,3,1,1,2,1,3,1,1,1,1,1,1,1,3,1,1,2,1,3,1,1,1,1,1,1,4,2,3,1,2,2,1,2,3,1,1,2,2,1,2,2,1,1,2,1,1,1,3,1,1,1,1,2,1,2,1,1,2,1,2,2,6,2,2,2,2,2,3,1,1,1,1,1,2,1,1,1,1,1,2,3,1,1,2,2,1,1,1,1,2,1,1,1,2,1,1,2,1,1,3,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,4,1,1,3,1,1,1,1,1,1,1,1,1,1,2,2,2,2,4,4,1,4,1,1,8,1,2,2,2,2,4,1,4,4,4,4,1,4,4,4,1,1,1,3,2,1,1,2,2,2,2,1,2,1,1,1,2,1,2,2,2,2,2,2,1,2,1,2,2,2,1,2,1,1,2,2,1,2,1,1,2,1,1,1,2,2,2,2,2,2,2,1,1,1,2,1,3,1,1,1,1,2,2,2,1,1,1,2,2,1,2,2,1,2,2,2,2,4,4,1,4,2,4,2,2,2,4,4,4,8,2,3,4,2,2,1,2,2,4,2,2,2,2,2,2,2,4,2,1,2,2,4,8,2,1,4,8,4,1,4,4,4,4,4,4,2,4,4,1,4,2,1,1,2,2,3,1,2,2,2,1,4,2,2,2,1,2,2,2,2,1,8,1,1,2,1,1,2,1,1,2,2,2,1,1,1,1,1,8,1,1,1,1,1,1,1,8,1,1,1,1,2,1,2,1,8,1,1,2,4,1,1,1,2,2,4,2,1,8,1,1,1]
theorem col58 : Wider.check dd58 yy58 7 plan58 := by decide +kernel
theorem good58 : Wider.Passes dd58 yy58 7 := Wider.checkSound smallD58 _ col58
theorem thin58 : Thin dd58 yy58 7 := plain good58
theorem limit58 : Wider.Avoid 11 7 Wider.hh58 := exclude Wider.agree58 Wider.cover58 thin58
#print axioms limit58
def dd59 : Bucket := Wider.dd59
def yy59 : Bucket := Wider.yy59
theorem smallD59 : Wider.Small dd59 := by
  have a : dd59.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan59 : Wider.Proof := .done [1,1,1,3,1,1,2,2,3,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,1,1,1,1,1,1,8,8,2,8,8,8,1,1,4,8,1,1,1,2,8,2,8,1,1,2,1,2,1,2,1,1,1,1,1,1,2,8,1,1,1,1,8,8,8,8,1,8,1,1,1,1,1,8,8,1,1,1,1,1,1,1,1,1,1,8,4,4,4,4,1,2,1,1,1,4,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,8,8,8,8,8,8,2,2,2,2,2,2,2,8,8,4,4,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,8,1,2,1,2,2,1,1,16,8,8,2,2,8,2,8,8,2,2,2,2,2,2,2,2,2,2,8,8,1,8,8,8,8,8,8,8,8,1,8,8,8,2,1,1,1,1,16,1,1,8,8,16,8,8,8,1,8,4,4,4,4,4,4,4,4,4,4,2,1,2,1,4,2,2,4,1,1]
theorem col59 : Wider.check dd59 yy59 7 plan59 := by decide +kernel
theorem good59 : Wider.Passes dd59 yy59 7 := Wider.checkSound smallD59 _ col59
theorem thin59 : Thin dd59 yy59 7 := plain good59
theorem limit59 : Wider.Avoid 11 7 Wider.hh59 := exclude Wider.agree59 Wider.cover59 thin59
#print axioms limit59
end Narrow
