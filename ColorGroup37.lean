import CheckHeavy
import ScreenGroup37
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf296 : Proof := (.done [1,2,1,1,4,1,2,1,1,1,4,1,1,4,2,1,2,1,1,2,2,2,1,8,2,2,4,4,8,2,1,1,1,1,1,3,1,1,1,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,8,2,2,1,1,2,4,8,2,2,1,4,4,1,1,1,1,1,1,2,1,1,2,2,2,2,2,1,1,8,4,4,4,8,2,2,2,2,2,2,2,2,2,2,4,4,4,1,1,1,1,4,1,4,1,1,8,1,1,8,1,3,1,1,1,1,1,1,1,1,1,1,8,1,8,1,1,2,1,1,2,2,1,8,1,8,8,8,4,1,1,1,1,1,1,1,1,1,8,1,1,4,4,8,4,4,8,8,1,1,1,1,1,1,4,2,2,2,2,2,2,2,2,2,2,2,2,2,8,2,8,2,2,2,2,8,2,4])
theorem ok296 : check dd296 yy296 7 pf296 := by decide +kernel
theorem good296 : Passes dd296 yy296 7 := checkSound (by intro z h;simp only [dd296,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf296 ok296
def pf297 : Proof := (.done [1,16,1,2,2,1,1,1,4,4,2,1,1,1,2,1,1,1,2,2,2,1,1,1,1,2,2,1,1,4,8,8,1,1,4,1,1,2,1,2,2,1,1,3,1,1,2,2,1,1,1,1,2,2,2,1,1,16,1,1,1,1,3,1,1,1,1,8,2,2,1,1,3,1,1,1,2,2,16,2,2,1,1,8,24,16,8,8,16,16,8,1,8,1,1,1,1,1,8,1,1,8,8,2,2,2,2,16,4,4,4,4,4,4,4,1,1,2,1,4,8,8,8,8,1,8,4,4,4,8,4,4,1,1,4,2,8,8,1,2,10,8,8,2,8,2,8,8,2,8,10,2,2,2,2,8,2,2,8,8,8,2,8,8,2,2,2,2,2,8,2,8,1,8,8,1,2,2,4,4,4,4,4,4,4,2,2,2,4,4,2,2,8,2,2,1,16,1,1,2,1,8,1,8,9,1,1,1,1,8,8,8,16,16,16,8,8,16,1,8,8,8,8,1,1,1,16,16,8,2,8,8,8,4,4,8,1,8,8,8,1,1,1,1,1,8,8,2,2,4,8,8,8,8,2,8,16,1])
theorem ok297 : check dd297 yy297 7 pf297 := by decide +kernel
theorem good297 : Passes dd297 yy297 7 := checkSound (by intro z h;simp only [dd297,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf297 ok297
def pf298 : Proof := (.done [1,1,2,4,4,1,1,1,1,1,1,1,4,1,1,1,1,1,1,8,2,2,4,2,2,2,2,2,2,3,1,2,2,2,1,1,2,1,4,4,4,1,4,1,4,1,1,4,2,2,8,2,2,2,3,1,2,2,1,2,1,1,8,2,2,2,4,2,2,2,2,2,1,8,2,2,8,8,8,1,1,8,2,8,2,2,4,2,8,8,2,4,2,2,2,2,1,4,1,1,2,1,4,8,2,2,2,3,1,2,1,1,4,8,2,4,2,1,4,2,2,2,2,8,8,4,1,4,4,8,2,1,1,8,2,1,1,8,1,1,1,1,1,1,1,8,1,1,1,8,1,1,8,1,8,1,1,1,1,1,1,1,4,8,4,4,2,2,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,2,2,2,2,2,2,1,2,2,1,2,2,8,2,2,2,2,1,1,2,8,1,2,1,1,1,1,1,1,8,1,1])
theorem ok298 : check dd298 yy298 7 pf298 := by decide +kernel
theorem good298 : Passes dd298 yy298 7 := checkSound (by intro z h;simp only [dd298,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf298 ok298
def pf299 : Proof := (.done [4,1,1,4,1,1,4,2,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,4,1,1,1,1,1,1,1,8,32,8,32,2,16,1,16,24,8,8,8,8,8,8,8,8,8,8,16,8,1,8,8,1,8,16,8,1,2,2,2,2,8,2,1,2,2,8,8,8,8,16,8,8,2,32,2,16,4,4,4,1,32,2,1,1,1,1,4,1,1,1,2,16,16,2,2,1,2,1,1,2,2,32,32,2,8,8,8,64,8,4,4,4,32,32,8,16,8,32,8,8,32,8,8,32,8,16,8,8,4,32,1,1,8,32,1,16,32,32,1,32,32,32,32,32,8,16,32,1,16,2,8,8,32,16,16,2,1,1,4,4,16,1,32,32,1,1,2,2,2,8,16,8,8,8,32,2,8,32,8,1,8,2])
theorem ok299 : check dd299 yy299 7 pf299 := by decide +kernel
theorem good299 : Passes dd299 yy299 7 := checkSound (by intro z h;simp only [dd299,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf299 ok299
def pf300 : Proof := (.done [4,8,4,8,4,4,2,8,8,8,2,16,1,2,2,2,2,2,2,8,8,8,8,2,8,1,8,2,1,1,3,1,1,2,1,1,1,1,1,1,1,2,2,1,1,3,1,2,2,8,2,1,1,2,1,2,2,2,2,2,2,2,8,4,4,2,2,2,2,2,2,2,2,1,1,2,1,1,1,1,2,1,8,1,1,1,1,4,4,4,1,16,16,16,16,16,16,1,1,1,1,1,8,4,8,16,16,1,1,1,1,8,4,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,2,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,2,4,1,1,1,1])
theorem ok300 : check dd300 yy300 7 pf300 := by decide +kernel
theorem good300 : Passes dd300 yy300 7 := checkSound (by intro z h;simp only [dd300,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf300 ok300
def pf301 : Proof := (.done [1,8,1,4,4,1,4,4,1,1,8,4,4,4,4,4,1,1,1,2,8,4,8,2,4,2,2,4,4,4,2,2,2,2,4,2,1,8,1,1,4,4,4,4,1,4,1,2,2,2,2,2,1,1,1,2,2,4,4,1,8,2,1,2,1,4,4,4,4,4,1,2,2,8,4,2,2,2,1,1,1,4,8,4,2,8,2,2,2,8,4,2,4,4,2,4,2,2,2,2,2,2])
theorem ok301 : check dd301 yy301 7 pf301 := by decide +kernel
theorem good301 : Passes dd301 yy301 7 := checkSound (by intro z h;simp only [dd301,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf301 ok301
def pf302 : Proof := (.done [1,1,1,2,2,8,8,2,1,1,1,1,4,1,4,2,1,1,1,4,1,1,1,8,1,1,1,1,1,1,1,2,4,4,1,1,1,1,1,4,8,2,2,2,8,8,8,1,1,8,1,8,3,2,8,1,1,8,1,1,1,1,1,1,1,8,1,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,1,2,8,2,1,1,1,1,2,2,8,4,2,8,2,6,4,2,2,4,8,1,1,2,2,2,8,4,8,4,8,8,1,4,1,1,4,1,1,1,4,4,4,4,4,1,4,4,16,2,1,4,2,2,1,1,1,1,8,2,1,1,8,2,1,8,1,8,1,4,2,4,8,8,8,1,4,4,16,2,8,16,2,8,16,4,4,1,1,1,1,16,1,1,8,8,8,8,8,4,2,1,1,1,1,1,1,8,1,1,16,1,16,2,2,2,2,2,2,1,1,1,1])
theorem ok302 : check dd302 yy302 7 pf302 := by decide +kernel
theorem good302 : Passes dd302 yy302 7 := checkSound (by intro z h;simp only [dd302,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf302 ok302
def pf303 : Proof := (.done [1,1,1,1,1,2,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,1,2,1,2,4,4,8,8,8,8,8,4,4,1,1,2,8,8,4,1,4,4,4,1,4,2,2,2,4,2,2,4,2,2,1,2,1,2,2,4,4,4,2,4,2,2,4,2,2,4,4,4,1,8,4,4,4,4,2,8,8,4,8,4,4,4,4,4,8,4,4,4,2,8,2,2,2,2,2,16,8,2,2,4,2,2,2,2,4,1,4,8,8,4,4,8,8,2,2,2,2,2,2])
theorem ok303 : check dd303 yy303 7 pf303 := by decide +kernel
theorem good303 : Passes dd303 yy303 7 := checkSound (by intro z h;simp only [dd303,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf303 ok303
#print axioms good303
end Quick
