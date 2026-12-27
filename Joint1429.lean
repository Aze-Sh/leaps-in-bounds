import Simples
import FamilyLists
import ScreenGroup178
import Trigger18
import Trigger19
import Trigger20
import Trigger21
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd1429 : Bucket := Quick.dd1429
def yy1429 : Bucket := [113273611,39543307,173695499,173744651,94570803,88400173,40056341,170079765,172176917,29843625,23308401,173224641,173748801,173225601,173749761,44354078,54731494,155394790,172172006,11229274,103240218,61869746,52660018,172700354,173744834,172701314,173745794,7660700,108030492,63464236,51873444,172177092,173221572,172701252,173745732,20468984,137909496,152589560,153638136,154162424,154670328,154682616,154685688,154686584,94585976,154686648,90759352,61919800,56844856,154686680,7302168,154686696,51856232,154686704,56638384,39532224,140195520,169555648,172701376,173225664,173618880,173684416,173741760,173745856,173748928,173749440,173749824,173749888,13855882,108013457,7319636,63453794,101405513,51171948,29861926,103252757]
theorem iso1429 : Span.HOK 12 Fast.src1429 dd1429 [] := by decide +kernel
theorem smallD1429 : Tall.Small dd1429 := by
  have a : dd1429.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY1429 : Tall.Small yy1429 := by
  have a : yy1429.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan1429 : Tall.Proof := (.done [2,2,2,2,1,2,4,4,4,2,1,16,16,16,16,4,2,2,2,1,4,8,1,16,16,16,16,4,4,2,16,16,16,16,16,8,8,8,8,8,8,8,8,8,1,8,8,8,1,8,4,8,2,8,8,16,16,16,16,16,16,16,16,16,16,16,16,16])
theorem col1429 : Tall.check dd1429 (yy1429.take 68) 5 plan1429 := by decide +kernel
theorem blockx1429w8 : Blocked dd1429 yy1429 5 68 := terminal smallY1429 (by decide +kernel) (Tall.checkSound smallD1429 _ col1429)
def pool1429 : ℕ := 0x313c18a871ea098619a4d860b53491e41d3101bec150ce04f220d36c8a52d9b40296cd9014b66980a5b32c052d9360296c5b014b46d80a5936c05299b60292cdb014366d8085b36c012d9b600d80eec1270a9e0317436849c2a7401bdb061270a9b036362381d8691c15a382e1270a9705a3447849c2a3c24e143e127089f093814f84982a7c24a153e1230a9f083854f809c2a7c296c99114966c88a5326c45219b620c5e1a90790c6586706a1c03a724e296c9a094966d04a5b22c252599610c8e1cc87601d64627521a055ac2d290c8b9928645cc34322e6152650f296cd8054a66d02a5b32415299960858ea1c438ec152a4336155119b0a898cd854a89c25a5a3093352d9105a969882c4b6c4166c06b0b
def bias1429 : ℕ := 0x7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped1429 : pool1429 = values yy1429 := by decide +kernel
theorem total1429 : bias1429 = high yy1429 := by decide +kernel
theorem count1429 : 76=yy1429.length := by decide +kernel
def chartx1429w7 : Bins := [labels 3 0x36002f0005,labels 4 0x160015000f0004,labels 11 0x3500330031002d002900280027002500240023001e,labels 3 0x2b002a0026]
theorem inspectx1429w7 : compactInspect dd1429 pool1429 bias1429 76 13855882 69 1 68 5 chartx1429w7 := by decide +kernel
theorem blockx1429w7 : Blocked dd1429 yy1429 5 69 := singleStep smallD1429 smallY1429 shaped1429 total1429 count1429 inspectx1429w7 blockx1429w8
def chartx1429w6 : Bins := [labels 4 0x34002c0013000f,labels 3 0x900050004,labels 12 0x3500330031002d002900280027002500240023001e0044,labels 3 0x2b002a0026]
theorem inspectx1429w6 : compactInspect dd1429 pool1429 bias1429 76 108013457 70 1 69 5 chartx1429w6 := by decide +kernel
theorem blockx1429w6 : Blocked dd1429 yy1429 5 70 := singleStep smallD1429 smallY1429 shaped1429 total1429 count1429 inspectx1429w6 blockx1429w7
def choosex1429w5 : Bucket := [0,4,5,69,15,68,21,29,30,35,36,37,38,39,40,41,42,43,45,47,49,51,52,53]
def pfx1429w5 : Tall.Proof := (.split 94570803 (.split 108013457 (.done [1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2]) (.done [1,2,1,1,1,2,4,4,4,4,4,4,4,4,4,4,4,4,4])) (.done [1,4,2,4,1,2,1,4,8,8,8,8,8,8,8,8,8,8,2,8,8,1,8]))
theorem pickx1429w5 : guard yy1429 7319636 1 71 70 := by decide +kernel
theorem clearx1429w5 : covers dd1429 yy1429 7319636 71 choosex1429w5 := by decide +kernel
theorem testx1429w5 : Tall.check (7319636::dd1429) (tail yy1429 choosex1429w5) 4 pfx1429w5 := by decide +kernel
theorem blockx1429w5 : Blocked dd1429 yy1429 5 71 := peel smallD1429 smallY1429 pickx1429w5 (by decide) clearx1429w5 (Tall.checkSound (by intro z m;rcases List.mem_cons.mp m with rfl|m;exact (by decide);exact smallD1429 _ m) _ testx1429w5) blockx1429w6
def choosex1429w4 : Bucket := [4,5,69,15,19,20,68,27,70,30,35,36,37,38,39,40,41,42,43,44,45,49,50,51,53]
def pfx1429w4 : Tall.Proof := (.split 51873444 (.split 94570803 (.split 88400173 (.done [1,1,1,1,1,1,1,1,1,1,1,1,1]) (.done [1,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1])) (.done [1,2,1,4,2,1,1,2,2,2,4,2,2,2,4,4,2,2,1,2,2])) (.split 88400173 (.split 108013457 (.split 44354078 (.done [1,1,1,1,1,1,1,1,1,1,1,1,1]) (.done [1,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1])) (.done [1,1,1,1,1,2,2,2,2,2,4,2,4,2,2,4,2,2,2])) (.done [2,1,2,2,1,2,1,4,4,4,4,4,8,4,8,4,4,2,8,4,1,4,4])))
theorem pickx1429w4 : guard yy1429 63453794 1 72 71 := by decide +kernel
theorem clearx1429w4 : covers dd1429 yy1429 63453794 72 choosex1429w4 := by decide +kernel
theorem testx1429w4 : Tall.check (63453794::dd1429) (tail yy1429 choosex1429w4) 4 pfx1429w4 := by decide +kernel
theorem blockx1429w4 : Blocked dd1429 yy1429 5 72 := peel smallD1429 smallY1429 pickx1429w4 (by decide) clearx1429w4 (Tall.checkSound (by intro z m;rcases List.mem_cons.mp m with rfl|m;exact (by decide);exact smallD1429 _ m) _ testx1429w4) blockx1429w5
def choosex1429w3 : Bucket := [4,5,10,69,15,68,21,71,27,70,30,35,36,37,38,39,40,41,42,43,45,46,49,51,53,54]
def pfx1429w3 : Tall.Proof := (.split 13855882 (.split 88400173 (.split 44354078 (.done [1,1,1,1,1,1,1,1,1,1,1,1,1]) (.done [2,1,1,2,1,1,1,1,2,1,2,1,1,2,1,1,1])) (.done [1,4,1,1,1,2,4,2,2,2,2,4,2,4,2,2,4,2,2,2,1])) (.split 51873444 (.split 94570803 (.done [1,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]) (.done [1,4,1,2,1,1,2,2,2,2,4,2,4,2,2,4,1,2,2,2])) (.done [2,2,2,2,1,1,4,8,4,4,4,4,4,8,4,8,4,4,8,1,4,4,4,1])))
theorem pickx1429w3 : guard yy1429 101405513 1 73 72 := by decide +kernel
theorem clearx1429w3 : covers dd1429 yy1429 101405513 73 choosex1429w3 := by decide +kernel
theorem testx1429w3 : Tall.check (101405513::dd1429) (tail yy1429 choosex1429w3) 4 pfx1429w3 := by decide +kernel
theorem blockx1429w3 : Blocked dd1429 yy1429 5 73 := peel smallD1429 smallY1429 pickx1429w3 (by decide) clearx1429w3 (Tall.checkSound (by intro z m;rcases List.mem_cons.mp m with rfl|m;exact (by decide);exact smallD1429 _ m) _ testx1429w3) blockx1429w4
def choosex1429w2 : Bucket := [0,4,6,7,8,10,69,11,12,13,14,19,68,21,23,24,25,26,27,70,31,32,50,55,56,57,58,59,60,61,62,63,64,65,66,67]
def pfx1429w2 : Tall.Proof := (.split 94570803 (.done [2,2,2,2,2,2,4,2,2,2,2,1,1,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4]) (.split 61869746 (.done [1,4,1,2,4,1,1,1,4,2,2,4,2,1,2,2,2,4,2,2,2,2,2,4,2,4,2]) (.done [2,1,1,1,1,1,2,2,2,2,4,2,2,2,2,2,1,4,8,1,1,4,4,4,4,8,4,4,4,8,4,4,4,8])))
theorem pickx1429w2 : guard yy1429 51171948 1 74 73 := by decide +kernel
theorem clearx1429w2 : covers dd1429 yy1429 51171948 74 choosex1429w2 := by decide +kernel
theorem testx1429w2 : Tall.check (51171948::dd1429) (tail yy1429 choosex1429w2) 4 pfx1429w2 := by decide +kernel
theorem blockx1429w2 : Blocked dd1429 yy1429 5 74 := peel smallD1429 smallY1429 pickx1429w2 (by decide) clearx1429w2 (Tall.checkSound (by intro z m;rcases List.mem_cons.mp m with rfl|m;exact (by decide);exact smallD1429 _ m) _ testx1429w2) blockx1429w3
def chartx1429w1 : Bins := [labels 7 0x2f001c001500140013000f0000,labels 15 0x3500330031002d002b002a00290028002700260025002400230049001b,labels 18 0x43004200410040003f003e003d003c003b003a003900380037000e000d000c000b0048,labels 1 0x45]
theorem inspectx1429w1 : compactInspect dd1429 pool1429 bias1429 76 29861926 75 1 74 5 chartx1429w1 := by decide +kernel
theorem blockx1429w1 : Blocked dd1429 yy1429 5 75 := singleStep smallD1429 smallY1429 shaped1429 total1429 count1429 inspectx1429w1 blockx1429w2
def choosex1429w0 : Bucket := [0,5,9,74,19,68,21,71,23,24,25,26,27,73,29,35,36,37,38,39,40,41,42,43,45,46,49,51,53,55,56,57,58,59,60,61,62,63,64,65,66,67]
def pfx1429w0 : Tall.Proof := (.split 88400173 (.done [1,2,4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2]) (.split 113273611 (.done [1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2]) (.done [1,1,2,2,4,8,2,8,2,8,1,1,1,4,4,4,4,4,4,4,4,4,4,1,4,4,4,8,8,8,8,8,8,8,8,8,8,8,8,8])))
theorem pickx1429w0 : guard yy1429 103252757 1 76 75 := by decide +kernel
theorem clearx1429w0 : covers dd1429 yy1429 103252757 76 choosex1429w0 := by decide +kernel
theorem testx1429w0 : Tall.check (103252757::dd1429) (tail yy1429 choosex1429w0) 4 pfx1429w0 := by decide +kernel
theorem blockx1429w0 : Blocked dd1429 yy1429 5 76 := peel smallD1429 smallY1429 pickx1429w0 (by decide) clearx1429w0 (Tall.checkSound (by intro z m;rcases List.mem_cons.mp m with rfl|m;exact (by decide);exact smallD1429 _ m) _ testx1429w0) blockx1429w1
theorem thin1429 : Thin dd1429 yy1429 5 := finalRows smallY1429 blockx1429w0
def omit1429 : Bucket := [173749952,154686712,90714481,85149097]
def perm1429 : Bucket := [0,1,2,3,4,5,75,6,7,8,9,72,10,69,11,12,13,14,15,16,17,18,74,19,20,68,21,22,71,23,24,25,26,27,28,73,29,70,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67]
theorem choice1429 : Span.exactList Quick.yy1429 omit1429 yy1429 perm1429 := by decide +kernel
theorem limit1429 : Span.Limit 12 5 Fast.src1429 := by
  apply Span.submit iso1429 Quick.cover1429 smallY1429 choice1429 thin1429
  intro v m
  simp only [omit1429,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact tick18
  · exact tick19
  · exact tick20
  · exact tick21
#print axioms limit1429
end Ribbon
