import ZBOut
import Tiled30
import WideScreen9
namespace Narrow
open F5 (Bucket Bins)
open Wider (Pair paid tile combineTile leftTile rightTile members Passes tiledSound)
set_option maxRecDepth 135000
set_option maxHeartbeats 380000000
def dd36 : Bucket := Wider.dd36
def yy36 : Bucket := Wider.yy36
theorem smallD36 : Wider.Small dd36 := by
  have a : dd36.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan36 : Wider.Proof := .done [8,8,1,2,1,2,1,16,1,16,1,2,1,16,1,2,1,2,1,2,1,16,1,3,1,1,1,16,1,1,16,2,16,2,2,1,2,2,32,2,2,2,16,16,1,2,2,16,2,2,2,2,2,2,16,1,1,1,4,2,4,4,8,1,1,4,1,16,16,16,2,2,2,2,16,8,1,1,1,4,8,1,4,16,4,1,16,2,2,2,16,1,1,16,2,16,16,16,2,2,16,16,2,2,32,16,16,2,2,1,1,16,2,8,8,4,8,4,8,8,8,4,4,4,4,4,4,4,4,2,1,1,1]
theorem col36 : Wider.check dd36 yy36 7 plan36 := by decide +kernel
theorem good36 : Wider.Passes dd36 yy36 7 := Wider.checkSound smallD36 _ col36
theorem thin36 : Thin dd36 yy36 7 := plain good36
theorem limit36 : Wider.Avoid 11 7 Wider.hh36 := exclude Wider.agree36 Wider.cover36 thin36
#print axioms limit36
def dd37 : Bucket := Wider.dd37
def yy37 : Bucket := Wider.yy37
theorem smallD37 : Wider.Small dd37 := by
  have a : dd37.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan37 : Wider.Proof := .done [4,4,4,8,4,16,4,4,4,4,4,4,1,4,1,8,1,2,4,2,4,4,4,4,4,16,4,8,8,8,8,8,4,4,8,2,2,4,4,4,8,4,4,8,4,2,8,4,8,4,8,4,8,1,1,2,16,2,2,2,1,8,16,2,4,2,2,2,2,2,2,2,1,1,2,2,1,1,1,2,1,2,2,2,2,2,2,2]
theorem col37 : Wider.check dd37 yy37 7 plan37 := by decide +kernel
theorem good37 : Wider.Passes dd37 yy37 7 := Wider.checkSound smallD37 _ col37
theorem thin37 : Thin dd37 yy37 7 := plain good37
theorem limit37 : Wider.Avoid 11 7 Wider.hh37 := exclude Wider.agree37 Wider.cover37 thin37
#print axioms limit37
def dd38 : Bucket := Wider.dd38
def yy38 : Bucket := Wider.yy38
theorem smallD38 : Wider.Small dd38 := by
  have a : dd38.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan38 : Wider.Proof := .done [2,8,1,1,1,1,1,1,8,16,2,2,2,16,8,1,1,2,8,2,8,1,2,1,1,1,3,1,1,1,1,2,2,2,2,2,2,2,8,2,2,2,2,2,8,2,2,2,2,8,2,8,2,2,2,2,2,8,2,2,2,2,2,2,8,2,2,2,2,1,4,1,16,4,4,8,8,8,8,4,16,16,16,16,8,1,1,2,2,2,2,2,2,2,2,2,2,2,2,1,4,1,1,1,1,2,2,2,2,2,2,2,2,2,1,1,4,4,4,4,4,4,4,1,1,2]
theorem col38 : Wider.check dd38 yy38 7 plan38 := by decide +kernel
theorem good38 : Wider.Passes dd38 yy38 7 := Wider.checkSound smallD38 _ col38
theorem thin38 : Thin dd38 yy38 7 := plain good38
theorem limit38 : Wider.Avoid 11 7 Wider.hh38 := exclude Wider.agree38 Wider.cover38 thin38
#print axioms limit38
def dd39 : Bucket := Wider.dd39
def yy39 : Bucket := Wider.yy39
theorem smallD39 : Wider.Small dd39 := by
  have a : dd39.all (fun y => decide (y<Wider.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan39 : Wider.Proof := .done [4,4,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,4,2,4,4,4,2,2,4,4,4,4,4,4,2,32,2,32,16,4,16,16,16,8,8,8,8,8,16,16,16,16,4,2,2,16,16,2,16,2,8,16,8,1,4,8,2,2,1,2,8,8,16,8,8,4,1,4,2,16,4,4,16,4,4,4,1,4,4,4,1,4,4,8,4,4,1,4,4,1,4,4,4,4,8,1,8,2,8,2,8,8,16,1,8,8,2,2,8,2,2,32,4,4,4,4,4,1,4,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,16,4,1,8]
theorem col39 : Wider.check dd39 yy39 7 plan39 := by decide +kernel
theorem good39 : Wider.Passes dd39 yy39 7 := Wider.checkSound smallD39 _ col39
theorem thin39 : Thin dd39 yy39 7 := plain good39
theorem limit39 : Wider.Avoid 11 7 Wider.hh39 := exclude Wider.agree39 Wider.cover39 thin39
#print axioms limit39
end Narrow
