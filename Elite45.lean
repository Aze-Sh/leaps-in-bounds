import ZBOut
import Tiled30
import WideScreen45
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd180 : Bucket := Wider.dd180
def yy180 : Bucket := Wider.yy180
theorem smallD180 : Wider.Small dd180 := by
  have a : dd180.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan180 : Wider.Proof := .done [1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,2,2,4,2,4,2,1,2,1,1,1,1,2,1,1,1,1,1,1,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,4,1,1,1,2,2,4,2,8,1,1,4,2,2,8,2,8,1,1,2,2,8,8,8,8,8,8,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,2,8,8,8,2,8,8,8]
theorem col180 : Wider.check dd180 yy180 7 plan180 := by decide +kernel
theorem good180 : Wider.Passes dd180 yy180 7 := Wider.checkSound smallD180 _ col180
theorem thin180 : Thin dd180 yy180 7 := plain good180
theorem limit180 : Wider.Avoid 11 7 Wider.hh180 := exclude Wider.agree180 Wider.cover180 thin180
#print axioms limit180
def dd181 : Bucket := Wider.dd181
def yy181 : Bucket := Wider.yy181
theorem smallD181 : Wider.Small dd181 := by
  have a : dd181.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan181 : Wider.Proof := .done [1,1,1,1,3,7,3,1,3,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,3,2,1,2,1,1,1,1,1,1,2,1,3,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,2,1,2,2,2,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,2,1,1,1,2,1,1,4,2,2,2,1,2,1,1,1,5,1,1,1,1,1,4,2,2,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,2,2,1,1,3,1,1,1,2,2,1,1,1,1,1,2,1,1,2,1,1,1,1,4,1,1,2,1,1,1,2,1,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
theorem col181 : Wider.check dd181 yy181 7 plan181 := by decide +kernel
theorem good181 : Wider.Passes dd181 yy181 7 := Wider.checkSound smallD181 _ col181
theorem thin181 : Thin dd181 yy181 7 := plain good181
theorem limit181 : Wider.Avoid 11 7 Wider.hh181 := exclude Wider.agree181 Wider.cover181 thin181
#print axioms limit181
def dd182 : Bucket := Wider.dd182
def yy182 : Bucket := Wider.yy182
theorem smallD182 : Wider.Small dd182 := by
  have a : dd182.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan182 : Wider.Proof := .done [1,1,1,3,2,3,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,1,1,1,1,1,1,1,1,8,1,8,2,2,2,2,2,2,2,2,1,8,1,1,1,8,4,4,1,1,4,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,2,1,4,1,1,1,8,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,2,2,4,4,1,8,8,8,2,8,8,2,1,1,1,1,1,8,2,1,2,8,1,2,1,4,2,8,2,2,2,2,2,2,2,8,8,2,2,2,2,4,4,4,4,4,4,4,4,4,1,1,4,1,4,4,4,4,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,2,1,1,8,4,4,1,2,2,2,8]
theorem col182 : Wider.check dd182 yy182 7 plan182 := by decide +kernel
theorem good182 : Wider.Passes dd182 yy182 7 := Wider.checkSound smallD182 _ col182
theorem thin182 : Thin dd182 yy182 7 := plain good182
theorem limit182 : Wider.Avoid 11 7 Wider.hh182 := exclude Wider.agree182 Wider.cover182 thin182
#print axioms limit182
def dd183 : Bucket := Wider.dd183
def yy183 : Bucket := Wider.yy183
theorem smallD183 : Wider.Small dd183 := by
  have a : dd183.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan183 : Wider.Proof := .done [64,8,1,1,1,1,8,1,8,8,4,1,32,8,32,1,1,1,1,1,2,1,64,1,4,2,1,1,32,2,32,32,16,32,1,3,1,1,1,1,1,1,1,1,64,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,32,8,8,1,1,1,2,1,2,1,32,1,32,8,16,16,4,4,4,4,16,16,16,16,64,16,16,16,32,32,32,16,8,24,8,8,8,8,8,8,8,8,8,8,8,8,16,8,16,32,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,32,8,32,2,8,8,8,8,4,2,64,64,4,2,32,2,32,2,2,64,64,2,1,2,2,2,2,2,2,2,2,4,64,4,4,2,2,2,2,2,2,2,2,4,64,4,32,4,2,2,2,4,4,4,8,16,1,32,1,1,64,8,2,1,1,64,8,1,8,32,32,32,2,4]
theorem col183 : Wider.check dd183 yy183 7 plan183 := by decide +kernel
theorem good183 : Wider.Passes dd183 yy183 7 := Wider.checkSound smallD183 _ col183
theorem thin183 : Thin dd183 yy183 7 := plain good183
theorem limit183 : Wider.Avoid 11 7 Wider.hh183 := exclude Wider.agree183 Wider.cover183 thin183
#print axioms limit183
end Narrow
