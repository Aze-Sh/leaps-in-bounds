import CheckHeavy
import ScreenGroup0
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf0 : Proof := (.split 75603313 (.done [1,1,1,1,1,1,1,1,1,1,1,1]) (.done [2,1,1,2,1,2,1,4,4,2,2,4,2,1,1,1,4,1,2,2,2,1,1,1,1,1,1,1,1,2,2,2,1,1,4]))
theorem ok0 : check dd0 yy0 3 pf0 := by decide +kernel
theorem good0 : Passes dd0 yy0 3 := checkSound (by intro z h;simp only [dd0,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf0 ok0
def pf1 : Proof := (.done [2,2,2,2,2,2,2,4,2,2,2,2,16,2,32,4,2,2,2,2,1,1,4,1,1,4,1,4,1,4,1,2,2,64,1,2,2,2,2,2,2,1,1,1,1,2,1,16,32,16,1,2,1,2,2,2,2,32,2,16,1,1,1,4,2,1,1,1,2,1,2,64,8,16,1,64,1,1,1,16,64,2,2,8,1,1,1,2,2,4,2,4,2,4,4,4,2,8,2,32,4,64,32,2,2,32,32,4,4,2,4,8,8,8,32,2,2,32,4,2,2,4,16,32,16,4,32,16,32,8,16,64,2,16,8,1,4,8,8,8,8,8,8,16,16,16,2,1,1,16,8,8,16,8,16,32,64,4,16,16,16,16,16,8,1,8,8,8,4,4,4,2,64,64,8,16,16,1,1,1,64,64,16,4,4,4,8,32,32,1,4,4,8,4,1,4,4,16,8,8,16,16,16,8,16,32,8,1,1,16,16,8,16,16,8,1,8,1,8,8,8,16,8,8,16,16,64,1,1,1,1,16,64,16,16,8,1])
theorem ok1 : check dd1 yy1 7 pf1 := by decide +kernel
theorem good1 : Passes dd1 yy1 7 := checkSound (by intro z h;simp only [dd1,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf1 ok1
def pf2 : Proof := (.done [2,4,8,16,8,2,2,16,2,8,4,4,2,8,4,16,4,4,2,4,4,4,2,2,2,2,4,2,2,4,8,8,8,16,2,16,16,16,16,8,1,1,1,1,1,1,1,1,2,4,1,1,2,2,8,2,8,2,4,4,8,8,4,8,8,4,16,16,2,8,8,8,2,8,8,2,2,16,16,4,2,2,2,2,16,4,8,8,16,4,4,4,4,16,4,2,8,8,8,4,2,4,4,4,2,4,2,16,8,1,8,8,4,1,1,1,1])
theorem ok2 : check dd2 yy2 7 pf2 := by decide +kernel
theorem good2 : Passes dd2 yy2 7 := checkSound (by intro z h;simp only [dd2,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf2 ok2
def pf3 : Proof := (.done [16,1,32,16,1,1,16,1,8,2,8,8,16,16,2,16,2,2,2,32,2,8,32,8,1,1,32,1,4,4,1,1,1,1,1,1,32,32,32,4,32,8,32,32,2,32,64,16,16,16,16,16,8,16,8,2,32,32,16,32,64,2,8,16,4,4,32,32,32,32,32,4,4,4,4,32,32,4,16,4,8,2,2,4,16,4,64,16,8,16,16,8,4,1,4,4,1,1,4,2,2,16,4,4,4,4,8,4,16,4,8,4,2,64,1,1,1,2,1,2,1,1,1,1,8,1,8,8,8,8,2,2,2,16,2,2,4,1,1,4,2,64,2,64,16,8,2,64,8,2,8,8,2,8,8,4,8,2,2,2,1,1,1,8,1,16,1,1,1,1,16,8,4,8,4,8,4,2,16,2,2,2,2,2,8,8,2,8,8,2,4,16,1,1,4,4,8,1,16,8])
theorem ok3 : check dd3 yy3 7 pf3 := by decide +kernel
theorem good3 : Passes dd3 yy3 7 := checkSound (by intro z h;simp only [dd3,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf3 ok3
def pf4 : Proof := (.done [4,1,4,4,32,4,32,4,16,16,2,16,16,2,4,4,2,2,16,2,8,8,1,1,1,1,8,2,1,1,1,8,8,4,16,4,1,8,4,4,4,4,8,16,4,4,1,8,4,2,1,1,2,1,4,8,8,8,16,8,1,2,1,2,2,8,8,8,2,8,2,8,8,8,2,1,8,8,4,4,8,8,2,1,4,4,8,8,2,8,2,4,1,1,1,1,1,1,8,4,4,8,16,4,16,16,16,16,16,2,16,8,8,8,16,16,16,4,8,8,8,8,4,8,8,8,4,2,4,1,4,4,4,1,1,1,1,8,4,8,1,4,32,4,16,2,16,2,4,2,8,2,2,2,8,8,2,4,1,1,4,8,4,4,4,1,1,8,2,1,1,4,2,16,2,8,2,1,8,8,2,2,1,8,8,8,4,8,8,2,2])
theorem ok4 : check dd4 yy4 7 pf4 := by decide +kernel
theorem good4 : Passes dd4 yy4 7 := checkSound (by intro z h;simp only [dd4,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf4 ok4
def pf5 : Proof := (.done [2,2,2,16,16,8,8,4,8,8,8,8,16,16,16,2,8,8,4,8,8,8,16,16,2,2,2,2,2,2,2,2,8,4,4,2,2,2,1,2,1,1,1,2,1,1,2,16,4,4,8,16,2,2,1,1,2,1,2,16,1,2,2,32,8,8,4,4,8,16,2,2,1,16,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,16,1,1,1,16,1,1,1,1,1,1,1,8,4,16,4,8,16,16,16,1,1,16,1,1,16,1,8,8,16,8,16,8,16,16,16,1,1,16,4,2,16,8,16,8,16,8,4,4,8,2,2,4,2,1,1,1,1,1,2,1,4,2,1,8,1,16,1,1,8,8])
theorem ok5 : check dd5 yy5 7 pf5 := by decide +kernel
theorem good5 : Passes dd5 yy5 7 := checkSound (by intro z h;simp only [dd5,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf5 ok5
def pf6 : Proof := (.done [4,4,2,16,4,1,1,8,4,2,1,1,1,1,1,1,1,1,4,4,32,32,4,4,2,32,4,2,1,1,2,4,4,4,2,2,4,4,4,4,4,4,4,1,1,2,2,2,2,2,2,2,2,2,2,2,4,4,4,2,2,2,2,2,2,2,2,2,32,16,16,32,32,2,32,1,1,1,1,1,1,2,1,2,1,4,4,4,16,8,1,1,1,8,4,4,32,1,4,4,2,2,16,16,16,32,4,8,8,1,2,4,16,16,2,16,16,2,2,16,4,4,2,4,2,16,16,16,2,16,4,4,4,4,4,2,8,4,4,4,8,1,1,1,1,1,1,1,1,1,1,2,4,2,2,2,1,1,1,4,8,8,8,32,8,4,16,16,1,2,2,2,4,4,4,4,4,4,4,2,4,2,16,2,4,4,16,8,4,8,2,2,4,4,4,32,4])
theorem ok6 : check dd6 yy6 7 pf6 := by decide +kernel
theorem good6 : Passes dd6 yy6 7 := checkSound (by intro z h;simp only [dd6,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf6 ok6
def pf7 : Proof := (.done [1,1,16,16,1,64,64,16,16,16,1,3,1,1,1,2,1,1,2,1,16,48,16,16,16,16,16,16,16,16,16,4,1,32,16,16,16,16,1,2,2,2,2,32,64,8,4,64,4,16,4,32,8,32,64,16,64,32,1,1,64,64,64,2,10,2,8,2,8,8,8,8,2,2,4,2,2,32,32,8,64,32,16,4,64,4,4,4,32,4,4,4,4,4,2,2,32,96,32,32,32,32,32,8,8,32,32,8,8,32,8,8,32,2,64,2,8,8,8,2,64,2,8,4,4,8,2,8,2,2,2,8,4,8,4,4,32,32,2,32,1,1,64,1,1,16,1,1,1,32,16,16,16,1,1,16,64,1,1,1,1,1,8,8,8,8,16,32,4,4,4,4,32,4,1,1,32,8,32,8,2,2,8,2,1,1,4,4,8,4,1,1,8,8,16,16,4,1,1,1,1,2,64,1,16,16,4,4,4,4,4,4,16,4,16,32,8,8,2,16,32,4,4,1,1,1,64,64,64,8,8,16,16,4,32,32,4,4,4,4,8,32,32,8,8,32,32,32,32,8,8,64,32,1,4,8,2,2,8,1,1,2,8,8,8,8,1,4,32,1,1,1,16,4,16,4,1,4,4,1])
theorem ok7 : check dd7 yy7 7 pf7 := by decide +kernel
theorem good7 : Passes dd7 yy7 7 := checkSound (by intro z h;simp only [dd7,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf7 ok7
#print axioms good7
end Quick
