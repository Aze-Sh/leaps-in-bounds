import CheckHeavy
import ScreenGroup19
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf152 : Proof := (.done [2,2,4,8,8,4,4,8,1,8,2,2,2,2,2,2,2,1,1,1,1,1,1,1,8,1,4,4,1,1,8,1,1,2,2,4,4,4,4,8,4,2,8,8,4,4,4,4,2,2,4,2,2,2,2,4,2,2,2,2,2,2,2,2,2,4,8,8,8,8,8,4,4,4,8,4,4,4,2,4,1,4,2,4,1,2,1,4,1,4,4,4,1,4])
theorem ok152 : check dd152 yy152 7 pf152 := by decide +kernel
theorem good152 : Passes dd152 yy152 7 := checkSound (by intro z h;simp only [dd152,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf152 ok152
def pf153 : Proof := (.done [2,1,4,4,4,4,4,2,2,8,2,2,2,1,2,2,2,1,2,1,2,1,2,2,2,2,2,2,2,4,2,3,8,4,8,2,2,8,2,8,1,1,2,6,2,2,2,2,2,1,2,1,2,2,1,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,4,1,1,1,1,1,4,4,1,1,1,1,4,4,4,4,4,1,1,1,1,4,1,1,2,1,1,1,4,1,4,1,1,1,2,4,4,1,4,1,8,4,8,2,2,1,2,1,2,1,1,1,2])
theorem ok153 : check dd153 yy153 7 pf153 := by decide +kernel
theorem good153 : Passes dd153 yy153 7 := checkSound (by intro z h;simp only [dd153,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf153 ok153
def pf154 : Proof := (.done [2,3,1,1,2,2,1,2,1,1,1,1,2,1,4,4,4,4,4,8,1,4,4,4,4,4,4,4,4,8,2,2,2,8,2,2,2,1,8,2,2,8,4,8,4,4,4,4,4,1,8,4,4,4,1,4,4,1,8,1,8,8,1,8,1,2,1,4,16,2,2,2,1,1,2,2,1,2,2,2,2,16,2,2,2,2,2,2,4,1,2,4,1,2,2,2,4,8,1,1,4,1,1,1,2,4,1,1,8,8,1,1,1,1,2,2,1,8,1,1,1,1,2,2,1,2,2,2,1])
theorem ok154 : check dd154 yy154 7 pf154 := by decide +kernel
theorem good154 : Passes dd154 yy154 7 := checkSound (by intro z h;simp only [dd154,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf154 ok154
def pf155 : Proof := (.done [4,4,4,4,4,2,4,4,4,4,1,4,1,4,1,1,1,1,1,1,2,2,2,2,2,1,2,2,1,2,4,2,1,1,4,4,1,1,1,3,2,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,2,4,4,2,2,2,2,2,2,4,1,8,1,1,1,2,1,1,1,2,2,8,2,2,2,1,3,1,1,1,1,1,2,2,1,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,4,2,8,2,2,2,2,8,4,6,2,4,2,2,2,2,2,2,2,2,2,8,4,1,2,2,2,2,2,1,1,1,1,1,1,1])
theorem ok155 : check dd155 yy155 7 pf155 := by decide +kernel
theorem good155 : Passes dd155 yy155 7 := checkSound (by intro z h;simp only [dd155,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf155 ok155
def pf156 : Proof := (.done [1,1,1,1,2,1,4,1,1,1,4,4,4,4,4,4,4,4,4,4,2,4,1,1,2,1,4,4,16,1,2,4,4,4,1,1,1,1,1,2,2,2,2,1,1,2,1,2,1,1,1,2,1,1,1,1,2,2,2,1,2,1,1,1,1,1,2,2,4,8,2,2,4,2,1,8,4,4,8,4,8,8,8,4,8,8,8,1,2,1,1,8,8,8,8,2,4,8,1,1,4,1,1,8,2,2,2,2,1,2,1,4,1,2,1,2,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2])
theorem ok156 : check dd156 yy156 7 pf156 := by decide +kernel
theorem good156 : Passes dd156 yy156 7 := checkSound (by intro z h;simp only [dd156,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf156 ok156
def pf157 : Proof := (.done [1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,8,2,1,2,2,2,2,16,2,2,2,4,1,4,8,1,1,16,4,1,2,2,2,1,2,4,8,8,4,4,2,2,4,4,8,4,8,8,4,4,1,8,8,1,8,2,2,2,2,4,2,2,2,8,4,2,4,2,2,1,1,2,4,4,2,4,1,1,1,8,2,2,4,8,8,2,4,4,4,2,2,4,8,4,1,1,2,2,2,2,2,2,2,2,2,2,2])
theorem ok157 : check dd157 yy157 7 pf157 := by decide +kernel
theorem good157 : Passes dd157 yy157 7 := checkSound (by intro z h;simp only [dd157,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf157 ok157
def pf158 : Proof := (.done [1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,8,1,8,1,2,2,2,8,1,1,8,2,2,8,2,1,2,2,2,2,2,1,2,2,2,1,1,1,1,1,4,4,16,1,1,1,2,2,1,1,8,8,8,8,16,1,8,4,4,4,16,4,16,4,16,16,4,4,4,16,4,4,8,4,4,1,1,1,1,1,2,1,1,1,2,10,2,2,2,2,2,2,2,1,3,1,2,1,1,2,1,3,1,1,2,2,2,1,2,1,1,2,2,2,1,1,1,2,1,2,1,1,1,1,1,1,1,2,1,3,1,1,2,1,1,1,1,1,1,2,2,8,8,2,2,2,2,2,1,2,2,2,2,2,10,2,2,2,2,8,2,2,2,2,2,1,2,2,2,2,1,2,1,2,1,2,2,2,2,2,2,16,2,2,2,2,2,1,1,2,2,1,8,16,16,8,1,16,2,16,2,16,2,2,16,16,16,16,16,8,16,8,16,2,8,16,1,1,1,8,8,1,1,8,1,16,2,4,4,4,4,16,16,4,4,4,4,4,2,4])
theorem ok158 : check dd158 yy158 7 pf158 := by decide +kernel
theorem good158 : Passes dd158 yy158 7 := checkSound (by intro z h;simp only [dd158,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf158 ok158
def pf159 : Proof := (.done [1,4,4,4,4,2,2,2,2,4,4,1,1,1,1,1,2,2,2,2,16,1,1,2,2,4,1,1,1,4,4,1,2,16,16,1,1,1,16,1,1,1,2,4,8,8,8,4,1,16,16,1,3,1,16,16,1,1,1,1,16,8,8,1,2,2,1,1,2,2,1,8,1,2,2,2,2,1,1,1,1,1,8,8,8,8,2,8,8,2,1,1,1,1,16,16,2,2,2,1,1,1,16,1,2,2,16,1,16,2,2,1,16,1,16,1,1,2,1,1,1,1,1,1,8,8,8,4,4,8,8,16,16,8,8])
theorem ok159 : check dd159 yy159 7 pf159 := by decide +kernel
theorem good159 : Passes dd159 yy159 7 := checkSound (by intro z h;simp only [dd159,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf159 ok159
#print axioms good159
end Quick
