import CheckHeavy
import ScreenGroup15
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf120 : Proof := (.done [4,16,4,16,8,8,16,4,4,8,16,8,1,8,2,4,4,4,12,16,4,4,4,16,4,4,8,4,4,4,4,16,16,4,4,16,4,4,8,8,8,4,4,4,4,4,4,4,4,4,4,2,2,8,2,2,2,4,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,8,2,2,2,8,2,2,2,2,16,16,2,16,16,16,4,4,8,8,2,4,2,16,1,3,1,2,16,2,1,1,1,16,16,1,2,2,1,1,1,1,1,4,1,16,16,16,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem ok120 : check dd120 yy120 7 pf120 := by decide +kernel
theorem good120 : Passes dd120 yy120 7 := checkSound (by intro z h;simp only [dd120,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf120 ok120
def pf121 : Proof := (.done [1,1,4,4,4,4,4,4,4,4,4,4,4,8,8,16,1,4,2,2,4,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,1,3,1,1,8,1,1,1,1,1,1,8,1,1,8,8,4,4,2,2,1,1,1,1,1,1,4,1,1,2,2,8,1,1,1,4,8,8,8,1,1,1,1,2,2,1,1,1,2,1,1,8,1,1,8,1,1,1,8,2,4,2,2,2,2,4,2,2,1,8,1,2,8,2,8,2,2,2,2,1,1,2,1,2,1,1,1,1,8,1,2,2,2,4,4,4,4,2,1,1,1,1,1,8,4,2,8,1,1,1,1,1,2,2])
theorem ok121 : check dd121 yy121 7 pf121 := by decide +kernel
theorem good121 : Passes dd121 yy121 7 := checkSound (by intro z h;simp only [dd121,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf121 ok121
def pf122 : Proof := (.done [1,8,1,1,4,2,2,1,2,2,2,2,2,2,8,2,4,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,4,8,2,2,2,2,1,2,2,2,2,1,1,1,2,2,2,2,4,4,4,2,2,1,1,1,8,1,1,1,2,2,4,2,2,1,8,1,1,1,1,8,4,1,1,1,4,1,1,4,4,4,8,1,4,1,1,1,2,4])
theorem ok122 : check dd122 yy122 7 pf122 := by decide +kernel
theorem good122 : Passes dd122 yy122 7 := checkSound (by intro z h;simp only [dd122,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf122 ok122
def pf123 : Proof := (.done [1,1,1,1,1,1,1,4,1,1,4,1,1,4,8,8,2,4,1,4,1,4,4,1,4,1,2,8,4,8,4,2,2,2,1,1,1,2,2,2,1,2,2,2,2,2,2,8,4,2,2,2,2,2,2,2,2,1,2,2,2,2,3,2,2,1,2,2,1,1,1,2,2,1,4,4,4,4,2,1,1,1,1,1,1,1,1,2])
theorem ok123 : check dd123 yy123 7 pf123 := by decide +kernel
theorem good123 : Passes dd123 yy123 7 := checkSound (by intro z h;simp only [dd123,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf123 ok123
def pf124 : Proof := (.done [1,1,4,4,2,6,2,4,2,4,2,2,2,1,4,4,2,4,4,4,4,4,4,4,4,1,1,1,4,1,4,4,4,4,4,4,1,3,1,1,1,1,1,1,1,2,2,2,1,1,1,8,1,2,1,2,1,1,2,1,2,1,4,1,4,4,1,4,4,4,1,2,1,2,4,4,4,1,4,4,4,4,2,2,1,8,8,2,8,1,8,2,2,2,1,1,2,4,1])
theorem ok124 : check dd124 yy124 7 pf124 := by decide +kernel
theorem good124 : Passes dd124 yy124 7 := checkSound (by intro z h;simp only [dd124,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf124 ok124
def pf125 : Proof := (.done [2,2,1,2,1,8,1,1,2,4,4,4,4,4,4,2,2,1,1,1,1,4,4,4,4,1,8,2,2,1,1,2,1,4,1,1,2,1,2,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,2,1,1,1,2,1,1,1,4,4,1,1,1,1,1,8,1,2,1,1,1,4,1])
theorem ok125 : check dd125 yy125 7 pf125 := by decide +kernel
theorem good125 : Passes dd125 yy125 7 := checkSound (by intro z h;simp only [dd125,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf125 ok125
def pf126 : Proof := (.done [1,1,1,2,2,2,2,1,4,4,1,2,2,2,8,4,8,8,4,4,2,1,2,2,1,4,4,4,4,1,1,4,4,2,2,8,8,2,2,2,2,2,8,2,4,4,4,4,2,2,2,1,1,1,4,1,1,1,8,2,2,8,1,8,8,2,2,2,2,2,4,1,1,2,8,2,2,2,2,2,8,2,2])
theorem ok126 : check dd126 yy126 7 pf126 := by decide +kernel
theorem good126 : Passes dd126 yy126 7 := checkSound (by intro z h;simp only [dd126,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf126 ok126
def pf127 : Proof := (.done [1,1,1,1,1,8,1,1,2,1,2,2,2,1,2,2,2,1,1,1,1,4,1,1,8,8,4,1,2,1,1,1,1,4,1,2,1,1,1,1,4,1,1,8,1,8,4,4,4,4,1,8,4,4,1,1,4,8,4,8,4,2,2,2,2,1,2,2,2,2,2,1,4,4,1,2,2,2,2,1,1,2,2,2,2,2,2,1,8,8,2,4,2,1,8,2,4])
theorem ok127 : check dd127 yy127 7 pf127 := by decide +kernel
theorem good127 : Passes dd127 yy127 7 := checkSound (by intro z h;simp only [dd127,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf127 ok127
#print axioms good127
end Quick
