import CheckHeavy
import ScreenGroup92
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf736 : Proof := (.done [2,1,2,2,4,4,1,1,1,1,1,2,1,2,1,1,2,1,2,2,2,2,4,4,2,4,2,1,2,2,2,1,2,2,1,2,2,1,2,2,4,2,1,1,2,1,2,4,1,1,4,1,2,4,4,4,4,4,4,4,2,4,1,1,2,1,4,1,2,2,2,2,2,2,2,2,4,4,1,1,4,1,2,2,4,1,4,1,4,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1])
theorem ok736 : check dd736 yy736 7 pf736 := by decide +kernel
theorem good736 : Passes dd736 yy736 7 := checkSound (by intro z h;simp only [dd736,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf736 ok736
def pf737 : Proof := (.done [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,4,1,1,2,8,2,2,1,1,2,2,2,2,1,1,3,2,2,2,1,2,2,2,1,2,2,2,1,1,1,1,1,1,2,2,2,1,2,1,2,2,4,1,4,2,2,4,4,4,8,4,4,2,1,2])
theorem ok737 : check dd737 yy737 7 pf737 := by decide +kernel
theorem good737 : Passes dd737 yy737 7 := checkSound (by intro z h;simp only [dd737,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf737 ok737
def pf738 : Proof := (.done [1,1,2,1,4,4,1,1,2,1,1,1,4,1,2,2,2,2,1,1,1,1,3,2,2,2,1,1,1,2,1,1,2,1,2,2,2,2,2,2,2,4,2,2,2,2,4,2,2,2,2,2,2,2,2,2,2,6,2,2,2,2,2,1,2,1,2,1,2,2,2,2,2,2,4,2,2,2,2,2,1,2,1,2,1,1,2,1,2,1,4,4,4,4,2,2,4,4,2,2,4,1,1,1,1,2,2,2,2,2,2,2])
theorem ok738 : check dd738 yy738 7 pf738 := by decide +kernel
theorem good738 : Passes dd738 yy738 7 := checkSound (by intro z h;simp only [dd738,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf738 ok738
def pf739 : Proof := (.done [2,2,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,2,2,1,2,4,2,2,2,2,2,2,4,2,2,2,2,4,2,2,1,1,1,1,1,1,2,1,2,1,1,1,2,2,2,2,2,2,2,1,4,4,4,4,4,2,1,4,4,4,2,2,2])
theorem ok739 : check dd739 yy739 7 pf739 := by decide +kernel
theorem good739 : Passes dd739 yy739 7 := checkSound (by intro z h;simp only [dd739,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf739 ok739
def pf740 : Proof := (.done [8,1,1,8,16,16,8,8,2,8,2,8,16,16,16,8,4,4,4,2,4,2,1,3,1,1,1,1,1,1,1,1,1,1,1,4,1,9,1,1,1,16,16,1,16,1,1,1,1,8,1,16,8,1,1,1,8,8,1,1,3,2,1,1,1,16,1,1,8,1,16,1,8,1,4,4,1,4,4,4,1,2,2,2,2,2,8,2,2,2,1,8,2,2,2,2,2,2,2,2,2,2,8,1,2,16,8,4,2,4,4,4,4,4,2,4,1,1,1,8,1,1,1,1,1,1,1,1,1,1,2,4,4,2,4,8,1,4,4,1,4,2,2,2,8,1,1,2,1,8,8,8,16,16,8,8,8,2,2,8,2,2,8,16,2,2,2,16,4,4,16,1,2,16,2,4,4,4,2,2,2,1,1,1,1,16,1,4,4,1,1,1,2,8,2,2,2,8,2,1,2])
theorem ok740 : check dd740 yy740 7 pf740 := by decide +kernel
theorem good740 : Passes dd740 yy740 7 := checkSound (by intro z h;simp only [dd740,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf740 ok740
def pf741 : Proof := (.done [1,1,1,1,1,1,2,1,1,2,16,2,16,1,1,2,2,2,1,2,2,2,16,16,16,2,2,4,1,1,1,2,8,1,1,1,1,3,1,1,1,1,1,1,1,3,2,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,4,1,1,1,1,1,2,2,2,2,2,1,4,4,8,4,4,4,16,8,16,16,8,1,16,2,2,4,2,2,6,4,2,4,2,2,4,4,4,4,4,4,4,4,2,4,4,8,8,4,16,4,2,4,2,16,8,1,2,8,8,1,2,1,2,16,4,2,8,8,4,4,2,2,2,2,2,1,1,1,1,1,2,2,2,2,1,1,2,1,2,4,4,4,4,4,4,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,16,1,1,16,1,4,2,2,2,1,1,8,4,4,4,8,2,8,4,8,2,2,4,2,8,1,2,1,4,4,4,4,16])
theorem ok741 : check dd741 yy741 7 pf741 := by decide +kernel
theorem good741 : Passes dd741 yy741 7 := checkSound (by intro z h;simp only [dd741,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf741 ok741
def pf742 : Proof := (.done [2,2,2,8,8,2,2,2,2,2,2,2,16,8,8,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,1,2,2,2,2,2,2,8,8,8,8,8,8,8,8,8,8,8,8,8,1,1,8,8,24,8,8,8,8,8,8,8,8,8,8,8,8,8,16,1,1,1,8,2,2,8,1,2,1,1,2,8,2,2,2,2,2,2,16,8,2,2,2,2,2,2,1,2,2,16,1,2,2,2,2,6,16,4,2,8,16,2,4,2,2,4,8,4,4,8,8,8,8,8,16,16,2,6,2,2,2,8,4,4,16,2,2,4,8,8,8,2,2,2,8,8,16,8,8,8,4,4,4,1,8,16,17,1,1,1,32,16,1,1,32,16,16,32,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,8,1,1,16,1,1,1,2,16,2,2,2,4,4,16,4,16,1,1,1,4,8,4,2,8,2,2,4,8,4,8,4,1,4,1,8,4,2,8,8,16,8,2,8,4,5,1,4,4,4,1,4,1,1,4,1,4,1,4,4,4,4,4,4,4,4,4,8,8,8,1,8,16,1,8,8,8,1,1,1,8,1,4,4,4,4,2,2,1,4,1,3,2,1,1,1,1,3,16,1,1,1,1,1,1,1,1,2,1,1,3,2,1,1,1,1,1,2,2,2,1,1,1,16,4,4,4,1,1,4,2,1,4,1,5,4,1,1,1,4,1,4,1,1,1,1,1,1,1,1,1,2,1,32,5,4,1,1,1,1,4,1,4,1,16,1,1,1,1,1,1,1,1,1,5,4,1,1,1,1,4,1,4,16,1,1,4,1,1])
theorem ok742 : check dd742 yy742 7 pf742 := by decide +kernel
theorem good742 : Passes dd742 yy742 7 := checkSound (by intro z h;simp only [dd742,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf742 ok742
def pf743 : Proof := (.done [32,32,32,4,4,1,4,2,6,2,2,4,2,2,4,2,4,2,2,4,2,2,2,2,2,2,1,1,1,1,2,1,1,2,2,2,2,2,1,1,2,16,4,16,16,1,16,1,1,3,2,1,2,1,2,2,2,2,2,1,1,2,2,2,1,2,2,1,2,4,1,4,2,2,2,16,16,16,16,16,16,4,4,16,4,32,32,2,4,8,16,8,8,16,8,8,8,8,4,4,16,16,16,16,16,16,16,16,16,16,32,1,1,1,1,1,1,1,16,1,1,1,1,1,32,1,1,16,1,8,1,2,16,2,16,2,2,2,2,8,2,2,16,16,16,16,16,16,8,16,16,16,16,16,16,16,2,2,32,2,2,2,8,16,16,8,8,8,8,8,1,2,1,1,1,1,1,1,1,1,1,4,1,1,4,2,2,2,2,2,2,2,2,1,2,1,4,1,4,4,4,1,2,2,2,2,2,1,2,2,1,2,1,2,10,2,2,2,2,2,8,2,2,2,4,1,4,2,2,4,2,2,2,4,4,2,1,1,1,1,1,1,2,2,16,2,2,1,1,2,32,2,2,2,2,2,2,2,16,8,2,2,8,4,2,16,8,8,1,2,4,4,16,2,8,16,8,4,8])
theorem ok743 : check dd743 yy743 7 pf743 := by decide +kernel
theorem good743 : Passes dd743 yy743 7 := checkSound (by intro z h;simp only [dd743,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf743 ok743
#print axioms good743
end Quick
