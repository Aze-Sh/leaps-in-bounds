import CheckHeavy
import ScreenGroup26
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf208 : Proof := (.done [1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,1,1,4,4,1,1,1,3,1,2,1,1,2,1,1,1,1,1,1,8,1,1,4,1,1,8,1,8,4,4,1,1,1,1,1,8,8,4,1,1,1,3,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,4,2,2,2,1,2,1,1,2,1,8,1,4,2,8,2,1,2,2,2,2,2,2,2,2,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,1,4,2,2])
theorem ok208 : check dd208 yy208 7 pf208 := by decide +kernel
theorem good208 : Passes dd208 yy208 7 := checkSound (by intro z h;simp only [dd208,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf208 ok208
def pf209 : Proof := (.done [8,2,8,1,2,2,8,8,2,1,1,4,4,4,4,2,2,2,2,2,2,4,2,8,2,2,2,2,2,1,1,2,2,2,2,2,2,4,1,1,2,4,8,8,4,2,2,2,2,4,4,4,2,4,2,2,4,4,4,1,4,2,2,2,4,4,4,4,4,4,1,2,2,2,4,1,4,4,4,1,2,1,1,2,1,1,1,1,1,2,2,1,8,1,8,4,4,8,1,2,8,4,4,4,4,1,1,8,2,4,1,1,8,2,1,1,4,4,4,1,1,1,1,1,1])
theorem ok209 : check dd209 yy209 7 pf209 := by decide +kernel
theorem good209 : Passes dd209 yy209 7 := checkSound (by intro z h;simp only [dd209,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf209 ok209
def pf210 : Proof := (.done [1,1,1,1,8,1,1,2,2,2,1,1,1,2,1,1,3,1,2,2,2,1,1,1,2,1,2,2,2,2,2,1,4,2,4,4,2,1,4,4,4,1,3,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,2,2,1,2,2,2,1,1,1,1,1,2,2,1,2,1,4,4,1,1,2,4,4,4,2,2,4,4,4,4,1,2,2,2,2,1,2,2,4,4,1,2,1,8,2])
theorem ok210 : check dd210 yy210 7 pf210 := by decide +kernel
theorem good210 : Passes dd210 yy210 7 := checkSound (by intro z h;simp only [dd210,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf210 ok210
def pf211 : Proof := (.done [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,4,1,4,2,1,2,1,1,2,8,8,2,2,4,2,1,1,4,4,2,4,4,1,1,4,4,1,4,4,4,4,2,4,4,4,4,1,2,2,4,4,4,2,4,4,4,1,1,4,1,2,8,1,4,4,4,1,4,1,1,4,4,1,4,4,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,8,1,2,4,4,1,1,1,1,4,4,1,4,1,1,4,1,1,4,1,1,1])
theorem ok211 : check dd211 yy211 7 pf211 := by decide +kernel
theorem good211 : Passes dd211 yy211 7 := checkSound (by intro z h;simp only [dd211,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf211 ok211
def pf212 : Proof := (.done [1,1,1,2,2,2,2,1,2,8,2,2,2,2,2,1,2,2,2,1,1,1,1,1,1,1,1,4,4,1,3,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,1,1,4,4,1,1,1,1,1,1,4,1,4,1,1,1,2,1,2,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,4,4,8,8,2,2,8,1,8,4,2,4,1,1,1,1,1,1,1,1,1,8,1,4,8,4,8,4,4,4,4,4,4,4,2,1,2,6,8,4,2,2,8,2,1,2,2,1,2,1,2,2,2,2,2,8,4,8,8,2,1,1,3,1,1,1,1,2,2,2,1,2,2,1,1,2,8,8,2,2,2,2,2,2,8,2,2,1])
theorem ok212 : check dd212 yy212 7 pf212 := by decide +kernel
theorem good212 : Passes dd212 yy212 7 := checkSound (by intro z h;simp only [dd212,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf212 ok212
def pf213 : Proof := (.done [4,4,4,4,4,2,2,8,2,2,2,2,2,2,2,2,8,2,2,2,2,2,2,2,1,2,4,4,4,2,1,2,4,2,1,1,4,4,2,1,1,4,1,4,4,1,1,8,1,4,4,4,1,4,1,2,2,1,1,1,1,2,1,3,1,1,2,1,2,1,2,1,1,2,4,2,2,2,2,2,2,1,1,1,1,1,2,1,2,2,2,2,1,2,2,1,4,4,1,1,2,1,2,2,4,2,1,1,1,1,4,8,8,4,8,2,8,1,1,1,2,2,1,1,1,2,1,1,1,4,4,1,1,1,1,1,1,1,1,1,1,1,2,1])
theorem ok213 : check dd213 yy213 7 pf213 := by decide +kernel
theorem good213 : Passes dd213 yy213 7 := checkSound (by intro z h;simp only [dd213,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf213 ok213
def pf214 : Proof := (.done [1,2,2,2,2,2,4,4,2,4,16,2,4,1,8,1,1,2,2,2,2,1,4,1,1,8,1,1,1,2,2,2,1,1,4,4,1,2,1,2,8,1,2,2,1,1,1,8,8,2,4,8,2,2,2,2,2,8,2,1,4,2,1,1,2,1,1,1,1,4,1,8,4,1,4,1,8,1,4,4,1,1,1,1,2,2,1,1,3,1,1,1,1,1,1,1,1,8,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,8,1,1,2,1,1,1,1,1,1,1,2,1,8,1,1,1,1,1,8,1])
theorem ok214 : check dd214 yy214 7 pf214 := by decide +kernel
theorem good214 : Passes dd214 yy214 7 := checkSound (by intro z h;simp only [dd214,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf214 ok214
def pf215 : Proof := (.done [1,2,2,2,2,1,2,2,2,2,2,4,2,2,2,2,2,4,1,2,2,2,2,2,2,4,2,2,1,1,8,2,2,4,4,8,1,2,2,4,2,2,2,2,2,2,2,2,2,2,1,1,4,1,2,4,1,1,3,2,1,2,2,1,1,2,1,1,2,1,1,1,1,4,1,4,4,2,4,2,2,2,2,2,2,1,2,2,1,4,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,8,2,2,2,2])
theorem ok215 : check dd215 yy215 7 pf215 := by decide +kernel
theorem good215 : Passes dd215 yy215 7 := checkSound (by intro z h;simp only [dd215,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf215 ok215
#print axioms good215
end Quick
