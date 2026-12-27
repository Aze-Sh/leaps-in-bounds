import CheckHeavy
import ScreenGroup65
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf520 : Proof := (.done [2,2,4,8,2,2,2,2,2,2,2,8,8,2,2,2,4,8,8,1,4,1,4,1,4,4,4,1,1,1,16,1,2,2,2,2,1,2,2,2,2,1,4,4,4,1,1,1,1,1,2,2,2,2,1,4,1,1,1,1,2,1,8,2,2,2,2,2,2,6,2,2,2,2,2,2,2,4,4,4,4,4,8,4,4,2,8,2,2,2,2,2,16,2,2,4,6,2,6,2,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,3,1,4,2,2,2,4,4,2,2,4,2,4,2,2,2,2,2,6,2,2,2,2,2,2,2,2,1,2,4,2,2,6,4,4,2,4,4,4,2,2,2,2,2,2,8,2,8,8,8,8,2,8,2,2,8,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,1,2,2,2,2,2,2,2,2,2,2,4,1,4,4,2,4,2,2,1,4,1,8,1,1,16,1,2,2,4,4,4,4,1,1,1,4,4,1,8,8,4,16,1,1,3,1,1,4,2,2,1,2,2,2,4,2,2,4,2,1,3,1,2,1,1,1,2,2,1,1,8,1,1,2,1,2,1,2,2,2,8,4,8,4,1,2,1,2,2,2,2,1,2,1,2,4,4,2,2,1,1,1,4,4,8,2,8,2,8,2,2,2,8,8,8,8,2,2,2,2,1,2,2,1,2,2,1,1,2,2,1])
theorem ok520 : check dd520 yy520 7 pf520 := by decide +kernel
theorem good520 : Passes dd520 yy520 7 := checkSound (by intro z h;simp only [dd520,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf520 ok520
def pf521 : Proof := (.done [8,8,4,2,8,8,1,4,12,4,4,4,4,4,1,4,1,4,4,4,4,4,4,4,4,4,4,4,8,8,8,2,2,4,4,4,2,2,4,1,1,8,2,8,8,2,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,3,1,2,2,1,1,2,1,1,4,2,4,2,2,8,2,2,4,4,4,1,2,1,4,2,1,1,1,2,2,3,1,2,2,1,1,2,1,2,2,1,2,8,2,1,4,1,1,4,2,2,8,2,4,4,4,1,4,4,4,4,8,4,8,4,1,4,1,1,1,1,1,1,16,2,2,4,16,4,1,1,1,1,1,1,4,2,2,2,2,2,1,4,1,1,1,1,1,1,4,1,1,1,2,1,2,3,1,2,2,1,1,2,1,1,1,4,1,8,2,1,1,1,1,1,4,4,4,4,2,4,1,1,1,2,2,2,1,2,4,1,8,4,1,1,8,2,8,2,4,8,16,1,1,2,2])
theorem ok521 : check dd521 yy521 7 pf521 := by decide +kernel
theorem good521 : Passes dd521 yy521 7 := checkSound (by intro z h;simp only [dd521,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf521 ok521
def pf522 : Proof := (.done [8,2,1,4,4,1,2,2,8,8,8,1,1,1,8,8,8,2,8,1,3,1,1,2,1,1,1,1,16,2,8,16,8,2,1,2,8,2,1,1,1,1,1,1,1,8,2,4,8,8,2,8,8,16,8,8,16,2,1,16,1,16,16,1,4,16,4,4,4,1,2,4,16,2,1,4,1,2,1,1,1,1,1,1,1,16,16,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,2,1,4,4,2,2,1,1,1,1,1,1,8,4,2,2,4,4,1,16,1,4])
theorem ok522 : check dd522 yy522 7 pf522 := by decide +kernel
theorem good522 : Passes dd522 yy522 7 := checkSound (by intro z h;simp only [dd522,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf522 ok522
def pf523 : Proof := (.done [1,4,1,1,4,1,1,2,4,4,16,16,4,16,8,2,4,4,4,1,2,4,4,2,4,4,8,2,2,8,8,2,8,8,16,16,16,4,2,8,8,8,4,4,8,8,8,8,8,8,4,8,8,16,1,1,4,16,1,1,1,1,1,1,1,1,1,1,1,16,1,2,1,1,1,1,1,1,1,1,2,2,8,16,2,4,1,1,1,1,1,1,1,4,8,8,4,4,4,4,8,1,8,1,16,1,8,2,16,16,16,8,8,8,8,8,8,2,8,8,8,4,8,2,4,4,4,4,8,4,8,4,4,8,8,8,8,8,8,2,2,2,8])
theorem ok523 : check dd523 yy523 7 pf523 := by decide +kernel
theorem good523 : Passes dd523 yy523 7 := checkSound (by intro z h;simp only [dd523,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf523 ok523
def pf524 : Proof := (.done [2,2,8,4,4,12,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,2,2,4,4,16,4,4,8,4,8,4,4,12,8,4,4,4,4,4,4,4,4,8,8,16,8,8,16,8,1,9,1,1,1,1,1,1,1,1,1,1,1,8,8,8,8,4,8,8,4,8,8,8,1,16,16,4,16,16,8,8,1,1,4,16,1,1,1,1,4,1,1,1,4,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,4,4,4,1,2,1,4,1,4,1,1,1,4,1,8,8,4,8,8,2,8,8,8,8,2,4,1,1,1,4,1,1,1,1,1,4,1,3,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,4,8,8,2,2,2,2,4,2,2,2,16,2,2,4,2,4,2,2,2,4,8,2,2,2,2,2,6,2,2,2,2,2,2,2,4,2,4,4,4,4,4,4,2,2,4,4,4,1,2,1,2,2,2,3,1,1,1,2,1,1,1,2,16,2,2,2,2,2,2,2,2,1,1,2,2,8,1,2,1,1,2,4,2,1,8,1,2,8,16,1,1,1,1,1,2,1,1,2,4,2,1,2,16])
theorem ok524 : check dd524 yy524 7 pf524 := by decide +kernel
theorem good524 : Passes dd524 yy524 7 := checkSound (by intro z h;simp only [dd524,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf524 ok524
def pf525 : Proof := (.done [4,8,4,8,2,2,2,16,8,2,4,4,4,4,1,2,8,16,1,4,4,4,4,4,4,8,8,8,8,8,16,2,16,16,16,4,16,16,4,8,1,4,4,2,16,2,1,1,2,8,1,8,8,2,2,2,2,1,1,1,8,2,1,1,16,3,1,2,1,1,1,1,2,2,1,1,1,1,1,1,2,1,8,8,1,4,1,8,8,1,1,1,4,2,1,4,16,2,2,8,2,4,2,4,4,16,1,4,16,16,4,4,2,2,1])
theorem ok525 : check dd525 yy525 7 pf525 := by decide +kernel
theorem good525 : Passes dd525 yy525 7 := checkSound (by intro z h;simp only [dd525,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf525 ok525
def pf526 : Proof := (.done [4,4,4,4,1,1,1,1,4,4,2,2,4,2,2,2,2,1,1,4,4,4,4,4,1,1,1,4,1,1,1,4,2,2,2,2,8,8,16,16,16,4,4,2,8,4,2,2,2,2,2,2,2,1,1,1,2,8,8,8,8,2,4,4,4,8,2,8,4,2,2,1,2,1,1,1,8,1,8,4,2,1,8,8,8,1,1,8,8,2,8,8,8,4,4,1,4,4,4,4,4,1,1,1,8,1,1])
theorem ok526 : check dd526 yy526 7 pf526 := by decide +kernel
theorem good526 : Passes dd526 yy526 7 := checkSound (by intro z h;simp only [dd526,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf526 ok526
def pf527 : Proof := (.done [8,1,8,1,1,8,4,1,4,8,1,2,4,8,8,8,8,8,8,8,2,4,4,4,4,2,2,2,8,2,2,2,2,4,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,1,2,1,1,1,2,2,16,2,2,16,16,16,2,2,2,2,2,2,2,1,1,4,1,1,2,3,1,2,2,1,2,1,2,16,1,16,2,1,2,2,2,1,2,4,16,2,2,2,1,1,2,8,2,2,1,8,8,4,4,1,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,1,1,8,16,2,8,2,2,2,8,2,2])
theorem ok527 : check dd527 yy527 7 pf527 := by decide +kernel
theorem good527 : Passes dd527 yy527 7 := checkSound (by intro z h;simp only [dd527,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf527 ok527
#print axioms good527
end Quick
