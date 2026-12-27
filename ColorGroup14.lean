import CheckHeavy
import ScreenGroup14
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf112 : Proof := (.done [1,4,1,1,4,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,3,3,1,3,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,8,3,1,1,1,1,8,1,2,1,1,2,1,1,4,1,8,1,1,1,1,2,1,1,3,1,1,8,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,4,2,2,1,4,4,1,2,1,1,2,2,2,2,2,4,2,1,4,4,8,1,2,1,1,1,1,1,2,2,2,1,1,1,2,2,2,1,1,4,4,4,4,2,2,2,2,2,2,4,4,4,2,8,8,1,4,4,4,4,8,2,2,4,1,4,8,8,8,1,1,1,2,2,16,1,1,1,2,2,2,2,2,2,2,2,2,2,1,8,2,4,4,2])
theorem ok112 : check dd112 yy112 7 pf112 := by decide +kernel
theorem good112 : Passes dd112 yy112 7 := checkSound (by intro z h;simp only [dd112,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf112 ok112
def pf113 : Proof := (.done [1,1,2,1,1,1,2,2,2,8,8,8,2,2,8,4,1,4,4,1,4,4,2,2,4,2,4,2,2,1,2,2,1,4,2,1,8,2,1,1,2,10,2,8,2,2,2,2,2,2,2,8,8,2,2,2,2,1,2,1,1,1,1,1,8,8,8,8,4,8,8,1,8,8,8,2,2,2,8,4,4,4,8,1,1,8,2,1,2,2,1,2,1,2,2,2,16,6,16,2,2,4,2,4,8,4,4,2,16,2,2,16,2,2,2,2,2,8,1,3,1,1,1,1,1,1,1,1,1,1,4,8,2,16,2,2,4,2,16,2,1,8,16,1,1,1,1,1,1,4,1,1,1,4,4,8,8,8,8,8,8,8,4,2,1,2,16,4,1])
theorem ok113 : check dd113 yy113 7 pf113 := by decide +kernel
theorem good113 : Passes dd113 yy113 7 := checkSound (by intro z h;simp only [dd113,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf113 ok113
def pf114 : Proof := (.done [2,2,2,2,2,2,2,2,2,1,1,1,16,1,2,1,1,1,3,2,1,1,1,2,2,2,1,2,1,2,1,2,2,2,2,2,2,1,2,2,2,8,2,2,2,8,2,2,2,2,4,2,2,2,2,2,16,2,2,2,16,2,1,1,1,16,16,2,2,2,4,16,4,4,8,16,16,4,4,4,1,2,16,16,16,16,8,4,4,1,1,8,4,8,1,1,8,2,1,1,8,1,1,1,1,4,8,8,8,8,8,4,8,4,8,8,1,4,2,4,4,4,8,4,8,1,1,1])
theorem ok114 : check dd114 yy114 7 pf114 := by decide +kernel
theorem good114 : Passes dd114 yy114 7 := checkSound (by intro z h;simp only [dd114,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf114 ok114
def pf115 : Proof := (.done [2,1,2,1,3,1,1,1,1,8,2,2,4,4,4,4,4,8,4,4,8,1,1,4,2,2,2,2,4,4,4,4,4,4,2,2,2,16,8,4,4,8,4,8,2,1,4,8,4,2,1,8,2,2,8,8,8,8,8,8,4,8,8,8,2,1,1,1,2,1,4,4,4,4,1,1,2,4,4,2,1,1,1,4,1,1,1,1,1,1,4,1,8,1,1,1,2,1,4,16,4,1,4,1,8,2,2,8,1,1,8,1,4,2,8,2,2,4,4,4,8,4,4,2,8,2,8,16,8,8,8,8,1,2,1,8,2,2,1,1,1])
theorem ok115 : check dd115 yy115 7 pf115 := by decide +kernel
theorem good115 : Passes dd115 yy115 7 := checkSound (by intro z h;simp only [dd115,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf115 ok115
def pf116 : Proof := (.done [2,1,4,2,1,1,2,2,4,1,1,1,1,2,2,2,2,2,2,1,3,2,2,2,2,1,1,2,2,2,1,1,2,2,1,2,1,2,1,1,2,2,8,2,2,2,2,1,1,2,1,1,3,2,1,2,2,1,1,1,2,1,2,2,4,8,8,4,4,4,4,4,2,6,4,4,2,4,2,2,4,2,4,8,2,2,4,8,2,4,4,2,2,2,2,1,1,2,1,8,2,2,2,2,2,2,2,1,2,1,1,1,1,1,1,1,8,2,2,2,2,1,1,1,8,1,8,1,1,1,2,8,1,1,1,2,2,1,1,2,4,4,4,1,4,8,8,8,8,1,1,1,1,8,1,1,4,8,2,2,2,2,4,4,4,4,4,2,1,4,4,4,4])
theorem ok116 : check dd116 yy116 7 pf116 := by decide +kernel
theorem good116 : Passes dd116 yy116 7 := checkSound (by intro z h;simp only [dd116,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf116 ok116
def pf117 : Proof := (.done [4,1,8,8,8,2,8,8,8,8,8,2,8,8,8,8,1,2,2,8,8,2,2,8,8,4,8,8,8,8,1,4,4,8,8,8,8,1,8,8,8,8,1,8,1,8,4,4,4,1,1,1,1,1,4,16,2,2,2,2,2,16,16,16,2,2,2,2,16,2,2,2,2,2,2,2,4,1,4,4,1,1,4,1,8,1,1,1,1,2,4,16,8,8,2,2,2,2,2,2,8,4,2,2,4,2,2,2,2,4,2,2,2,2,2])
theorem ok117 : check dd117 yy117 7 pf117 := by decide +kernel
theorem good117 : Passes dd117 yy117 7 := checkSound (by intro z h;simp only [dd117,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf117 ok117
def pf118 : Proof := (.done [8,8,24,8,8,8,8,8,8,8,8,8,8,2,1,8,1,8,8,8,16,8,8,16,4,16,16,16,16,16,16,16,8,1,2,2,4,4,4,4,1,2,4,2,32,32,32,32,4,32,16,2,32,2,1,2,6,2,2,2,2,2,2,2,2,8,1,16,32,1,1,32,1,1,32,32,2,2,2,1,3,32,16,32,1,2,1,1,1,1,32,16,2,16,16,16,1,1,1,16,1,1,16,16,1,16,1,8,8,8,16,8,2,8,4,4,8,8,2,2,16,2,2,4,2,4,2,4,1,2,2,2,2,2,2,2,2,1,2,2,4,8,1,8,8,16,8,16,1,1,2,1,1,1,8,16,1,8,2,8,8,8,2,1,2,2,2,1,1])
theorem ok118 : check dd118 yy118 7 pf118 := by decide +kernel
theorem good118 : Passes dd118 yy118 7 := checkSound (by intro z h;simp only [dd118,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf118 ok118
def pf119 : Proof := (.done [1,2,1,1,1,2,32,2,1,2,1,1,2,1,32,2,1,1,1,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,10,2,2,2,2,2,2,2,2,2,2,2,2,8,1,2,8,32,2,32,1,2,2,1,2,2,1,2,6,2,6,2,2,6,2,2,2,2,2,2,2,2,2,2,2,4,4,4,2,2,2,2,2,2,16,4,2,2,2,2,2,2,16,16,16,2,2,2,2,2,4,32,4,32,32,2,2,2,2,4,2,2,2,2,2,2,2,2,8,1,2,1,32,4,5,1,1,32,32,1,1,1,1,1,2,4,4,32,2,2,2,16,16,16,16,4,2,16,2,1,1,1,32,1,1,1,2,2,2,2,32,16,32,16,2,2,2,2,2,2,2,4,2,2,2,1,4,1,16,8,1,4,1,1,1,4,4,1,1,9,8,8,1,1,1,16,1,1,1,1,16,16,16,1,16,32,1,1,16,1,1,1,17,1,1,1,16,1,1,1,1,16,1,1,1,1,1,1,1,1,1,8,8,8,8,8,2,2,2,2,8,2,1,1,1,16,1,8,16,1,2,2,4,2,2,2,2,8,8,8,8,2,2,2,2,2,2,8,2,2,2,8,8,1,8,8,1,8,8,16,1,8,1,8,8,8,2,2,2,2,4,16,2,2,32,2,2,2,8,4,1,1,1,16,16,1,2,4,8,4,2,1,1,2,4,4,4,4,16,4,4,32,4,1,16,1,16,4,8,8,16,16,16,4,4,4,4,4,4,4,4,16,4,16,8])
theorem ok119 : check dd119 yy119 7 pf119 := by decide +kernel
theorem good119 : Passes dd119 yy119 7 := checkSound (by intro z h;simp only [dd119,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf119 ok119
#print axioms good119
end Quick
