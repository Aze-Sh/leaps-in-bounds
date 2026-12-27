import Simples
import FamilyLists
import ScreenGroup0
import Trigger1
import Trigger2
import Trigger3
import Trigger4
import Trigger5
import Trigger6
import Trigger7
import Trigger8
import Trigger9
import Trigger10
import Trigger11
import Trigger12
import Trigger13
import Trigger14
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd0 : Bucket := Quick.dd0
def yy0 : Bucket := [5558863,151212431,143839767,88430727,25547051,173298251,68408397,157438349,56807566,171266574,38179542,54696150,514710,168219286,50714774,3398166,171266582,136780678,6773382,56809606,56809610,171266588]
theorem iso0 : Span.HOK 11 F5.h0 dd0 [] := by decide +kernel
theorem smallD0 : Tall.Small dd0 := by
  have a : dd0.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY0 : Tall.Small yy0 := by
  have a : yy0.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan0 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem col0 : Tall.check dd0 (yy0.take 22) 1 plan0 := by decide +kernel
theorem blockx0w0 : Blocked dd0 yy0 1 22 := terminal smallY0 (by decide +kernel) (Tall.checkSound smallD0 _ col0)
theorem thin0 : Thin dd0 yy0 1 := finalRows smallY0 blockx0w0
def omit0 : Bucket := [137694006,75603313,54693078,84118772,9801522,1023030,142646131,71376341,136649526,37919958,174477958,137698070,210940437,96811139]
def perm0 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
theorem choice0 : Span.exactList Quick.yy0 omit0 yy0 perm0 := by decide +kernel
theorem limit0 : Span.Limit 11 1 F5.h0 := by
  apply Span.submit iso0 Quick.cover0 smallY0 choice0 thin0
  intro v m
  simp only [omit0,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tick1
  · exact tick2
  · exact tick3
  · exact tick4
  · exact tick5
  · exact tick6
  · exact tick7
  · exact tick8
  · exact tick9
  · exact tick10
  · exact tick11
  · exact tick12
  · exact tick13
  · exact tick14
#print axioms limit0
end Ribbon
