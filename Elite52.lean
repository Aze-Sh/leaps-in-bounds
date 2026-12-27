import ZBOut
import Tiled30
import WideScreen52
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd208 : Bucket := Wider.dd208
def yy208 : Bucket := Wider.yy208
theorem smallD208 : Wider.Small dd208 := by
  have a : dd208.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan208 : Wider.Proof := .done [8,8,8,4,8,8,4,2,2,8,2,8,8,2,2,2,8,2,2,2,2,2,2,4,8,2,8,8,4,8,8,32,8,8,4,8,8,32,32,32,4,8,8,8,8,8,8,8,8,8,8,8,8,8,16,16,1,16,16,1,4,4,8,8,4,16,2,8,2,32,32,1,1,32,32,1,8,32,8,2,2,2,2,2,2,2,2,32,4,4,4,8,4,4,4,2,2,2,2,4,2,4,1,1,1,1,1,1,1,1,1,4,1,1,2,2,2,1,1,2,2,2,2,16,2,16,2,2,2,2,2,4,16,2,2,2,2,2,16,4,4,2,2,1,2,1,32,32,1,1,1,1,1,1,1,1,1,32,16,4,8,1,32,1,1,16,16,16,16,16,1,32,16,16,16,16,8,16,2,16,32,16,4,16,16,16,32,8,8,32,32,4,16,16,16,1,3,1,1,16,1,1,1,1,1,2,2,2,1,2,1,1,1,16,1,16,1,4,16,16,16]
theorem col208 : Wider.check dd208 yy208 7 plan208 := by decide +kernel
theorem good208 : Wider.Passes dd208 yy208 7 := Wider.checkSound smallD208 _ col208
theorem thin208 : Thin dd208 yy208 7 := plain good208
theorem limit208 : Wider.Avoid 11 7 Wider.hh208 := exclude Wider.agree208 Wider.cover208 thin208
#print axioms limit208
def dd209 : Bucket := Wider.dd209
def yy209 : Bucket := Wider.yy209
theorem smallD209 : Wider.Small dd209 := by
  have a : dd209.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan209 : Wider.Proof := .done [16,8,16,8,8,16,16,16,1,2,1,4,8,16,2,4,2,2,2,2,2,2,2,16,2,4,2,4,16,2,4,4,4,2,2,8,8,4,2,2,8,4,2,8,2,8,2,4,4,8,4,4,2,8,2,4,2,2,4,2,4,4,4,8,8,8,2,1,8,16,1,1,1,1,1,1,4,1,1,1,1,8,8,4,1,4,4,4,8,8,1,4,1,1,1]
theorem col209 : Wider.check dd209 yy209 7 plan209 := by decide +kernel
theorem good209 : Wider.Passes dd209 yy209 7 := Wider.checkSound smallD209 _ col209
theorem thin209 : Thin dd209 yy209 7 := plain good209
theorem limit209 : Wider.Avoid 11 7 Wider.hh209 := exclude Wider.agree209 Wider.cover209 thin209
#print axioms limit209
def dd210 : Bucket := Wider.dd210
def yy210 : Bucket := Wider.yy210
theorem smallD210 : Wider.Small dd210 := by
  have a : dd210.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan210 : Wider.Proof := .done [4,4,4,4,8,8,8,4,4,4,4,8,8,8,2,8,2,8,32,2,2,4,4,4,8,4,8,2,2,8,2,8,8,40,8,8,8,8,8,8,8,8,8,4,4,4,2,2,4,4,4,4,2,8,8,2,8,8,8,8,2,2,8,8,4,8,8,8,8,8,8,8,8,64,8,32,8,4,8,8,64,4,16,4,16,16,16,8,8,8,8,8,8,16,8,8,16,8,2,2,2,64,1,2,2,2,1,64,8,8,2,2,1,32,2,2,2,2,16,2,6,2,2,2,2,2,8,8,2,2,2,2,16,2,2,8,2,8,8,2,2,4,2,4,64,4,1,2,2,2,8,4,16,16,16,64,2,16,8,2,2,2,16,16,16,4,8,4,4,16,4,4,1,8,8,8,4,8,8,8,4,4,64,2,2,1,4,32,2,1,4,2,2,32,2,8,4,8,2,4,2,64,64,4,1,2,4,4,2,2,2,8,1,1,1,1,1,1,1,2,2,2,8,4,4,4,16,16,16,2,16,2,2,1,4,16,2,32,2,1,1,1,1,1,32,2,8,8,8,1,1,1,1,1,8,1,8,1,8,16,4,1,1,1,4,8,16,8,1,2,32,1,1,1,1,1,1,1,1,1,1,8,8,1,9,1,1,1,1,1,1,1,1,8,1,1,1,1,8,1,1,1,1,16,1,1,1,1,2,32,2,16,2,2,2,1,1,2,3,2,1,2,2,1,1,1,2,2,1,2,1,1,2,2,2,32,16,2,32,1,1,32,1,1,2,3,2,1,2,1,1,1,32,1,1,1,1,1,2,2,2,1]
theorem col210 : Wider.check dd210 yy210 7 plan210 := by decide +kernel
theorem good210 : Wider.Passes dd210 yy210 7 := Wider.checkSound smallD210 _ col210
theorem thin210 : Thin dd210 yy210 7 := plain good210
theorem limit210 : Wider.Avoid 11 7 Wider.hh210 := exclude Wider.agree210 Wider.cover210 thin210
#print axioms limit210
def dd211 : Bucket := Wider.dd211
def yy211 : Bucket := Wider.yy211
theorem smallD211 : Wider.Small dd211 := by
  have a : dd211.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan211 : Wider.Proof := .done [64,16,16,16,4,16,8,8,16,4,8,2,10,2,8,2,16,2,2,16,2,4,16,2,2,4,16,8,4,4,4,8,8,16,64,2,2,32,64,66,2,2,2,64,64,64,64,2,64,2,16,4,16,32,64,2,16,32,32,2,1,16,16,16,2,16,16,16,4,4,2,2,16,2,2,4,16,64,4,16,4,2,2,16,16,2,2,8,16,20,4,4,8,16,16,16,16,32,2,32,8,4,32,16,16,16,16,2,16,16,16,16,2,16,64,16,8,64,2,16,16,16,2,2,4,16,8,8,4,32,2,8,4,12,4,4,4,16,8,4,4,2,4,8,4,8,64,32,32,4,8,8,16,16,8,8,4,4,2,2,2,4,4,2,2,2,2,2,4,2,2,2,8,2,8,4,4,16,4,8,64,8,8,8,8,8,4,8,4,4,8,8,2,2,1,1,32,8,1,4,2,64,32,32,32,2,2,6,2,2,2,2,32,4,8,4,32,32,2,8,4,2,32,16,32,2,2,4,4,4,4,4,8,2,8,4,2,2,2,64,8,16,2,16,16,16,8,8,16,16,16,16,16,2,1,1,32,32,64,16,32,1,64,32,32,1,32,1,3,1,2,1,32,2,2,1,2,2,32,16,2,32,32,4,2,2,32,8,16,2,2,32,2,1,2,2,2,2,2,2,32,1,2,8,2,2,32,32,4,1,1,16,4,4,4,32,1,1,2,4,4,4,4,4,4,1,8,8,4,2,8,4,8,2,2,2,2,2,2,4,4,4,4,4,8,4,4,64,2,2,8,1,8,1,1,1,1,1,1,1,8,8,1,1,1,2,2,1,8,1,2]
theorem col211 : Wider.check dd211 yy211 7 plan211 := by decide +kernel
theorem good211 : Wider.Passes dd211 yy211 7 := Wider.checkSound smallD211 _ col211
theorem thin211 : Thin dd211 yy211 7 := plain good211
theorem limit211 : Wider.Avoid 11 7 Wider.hh211 := exclude Wider.agree211 Wider.cover211 thin211
#print axioms limit211
end Narrow
