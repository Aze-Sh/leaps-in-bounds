import CheckHeavy
import ScreenGroup31
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf248 : Proof := (.done [4,2,1,1,1,2,2,1,16,1,1,2,1,8,1,1,4,4,2,2,2,4,2,4,4,8,2,2,8,2,2,2,4,2,8,2,2,2,8,8,2,1,2,1,1,1,1,1,1,1,1,1,4,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,4,4,1,1,1,1,2,16,1,4,2,1,1,16,1,1,1,1,1,1,1,8,8,8,1,8,1,2,2,1,1,3,1,8,1,2,1,3,2,1,1,2,1,1,2,1,2,1,1,3,1,1,1,1,1,1,1,1,3,2,1,1,2,1,1,2,1,2,1,16,2,16,3,2,2,2,2,1,1,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,8,1,1,8,2,3,2,8,2,1,2,1,1,1,2,1,1,16,16,16,2,1,1,1,8,2,2,2,8,2,3,2,2,2,1,2,1,2,2,1,1,8,2,2,2,1,1,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,16,1,1,8,1,1,8,16,1,8,1,1,2,16,2,2,2,16,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,2,4,4,4,4,2,8,4,2,2,2,2,1,2,1,1,2,2,8,8,1,1,4,8,1,8])
theorem ok248 : check dd248 yy248 7 pf248 := by decide +kernel
theorem good248 : Passes dd248 yy248 7 := checkSound (by intro z h;simp only [dd248,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf248 ok248
def pf249 : Proof := (.done [2,2,8,8,1,2,1,2,2,2,8,2,2,2,2,8,8,8,4,1,2,8,2,2,2,1,4,1,4,1,8,4,1,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,2,1,4,4,2,4,1,8,1,1,1,1,1,8,8,8,2,2,2,2,2,2,8,8,1,8,4,1,2,2,2,4,8,1,2,8,8,8,8,4,1,4,8,8,1,4,8,8,8,2,8,8,4,4,4,4,1,1,1,1,1,1,1,1,1,1,4,4,4,4,2,2,1,2,1,1,1,2,4,1,3,2,1,2,2,1,1,2,4,1,2,4,2,2,1,1,1,1,2,1,4,1,1,4,4,4,1,4,1])
theorem ok249 : check dd249 yy249 7 pf249 := by decide +kernel
theorem good249 : Passes dd249 yy249 7 := checkSound (by intro z h;simp only [dd249,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf249 ok249
def pf250 : Proof := (.done [2,2,2,2,1,1,1,2,2,1,2,2,2,2,1,1,1,1,2,2,2,4,4,2,2,2,1,1,1,1,1,1,2,1,1,2,2,2,4,2,2,4,2,1,2,4,2,2,1,4,4,4,4,1,2,4,4,4,4,4,1,2,4,4,4])
theorem ok250 : check dd250 yy250 7 pf250 := by decide +kernel
theorem good250 : Passes dd250 yy250 7 := checkSound (by intro z h;simp only [dd250,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf250 ok250
def pf251 : Proof := (.done [1,8,8,1,2,4,1,4,2,4,8,4,4,4,8,4,4,8,4,1,8,2,4,2,4,4,4,8,4,1,1,1,1,8,8,8,1,8,8,1,1,4,2,1,8,4,4,2,2,4,4,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,8,1,1,1,1,1,1,1,1,4,2,2,4,8,4,8,1,2,1,1,2,2,1,2,1,1,1,2,2,1,2,2,2,2,2,1,1,8,1,1,2,1,1,1,1,1,1,1,1,1,1,2,4,1,2,8,2,8,1,8,1,2,3,1,2,1,1,8,1,1,1,8,1,2,8,2,2,8,2,8,2,1,1,1,1,1,2,3,1,1,1,1,1,1,2,8,8,1,1,2,1,2,1,8,2,2,2,1,8,1,2,2,16,8,2,2,2,8,16,2,2,2,2,1,2,2,2,4,16,1,1,1,1,2,1,1,4,1,2,2,2,2,2,2,2,2,2,1,2,4,1,2,2,1,2,16,2,2,2,2])
theorem ok251 : check dd251 yy251 7 pf251 := by decide +kernel
theorem good251 : Passes dd251 yy251 7 := checkSound (by intro z h;simp only [dd251,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf251 ok251
def pf252 : Proof := (.done [1,1,1,1,1,1,1,1,2,1,1,2,2,2,1,2,1,1,1,1,1,1,2,2,1,4,2,1,2,1,2,2,1,2,2,2,2,1,4,2,2,2,1,1,1,1,3,1,1,1,1,2,1,1,1,1,2,1,1,1,4,1,1,1,1,1,1,1,1,4,2,1,4,4,1,1,4,1,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,4,4,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,4,2,2,2,2,2,2,2,2,2,2,2])
theorem ok252 : check dd252 yy252 7 pf252 := by decide +kernel
theorem good252 : Passes dd252 yy252 7 := checkSound (by intro z h;simp only [dd252,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf252 ok252
def pf253 : Proof := (.done [1,2,2,2,2,1,2,2,2,2,1,4,2,2,2,2,1,2,2,1,4,1,8,2,4,2,2,2,2,2,2,4,4,2,2,2,2,1,2,2,2,1,1,1,1,1,4,1,2,8,8,8,4,8,2,1,4,8,2,2,8,1,8,8,8,8,1,2,2,8,4,8,1,3,1,1,2,1,8,1,1,1,2,8,1,8,8,1,1,8,4,4,2,4,4,2,2,4,4,4,4,2,2,2,4,4,12,4,4,4,4,4,4,1,4,1,4,4,4,4,4,4,8,8,8,1,1,16,1,8,2,2,4,4,4,2,1,2,2,1,1,2])
theorem ok253 : check dd253 yy253 7 pf253 := by decide +kernel
theorem good253 : Passes dd253 yy253 7 := checkSound (by intro z h;simp only [dd253,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf253 ok253
def pf254 : Proof := (.done [16,16,16,1,8,1,1,2,2,8,1,8,8,8,1,16,1,16,1,16,8,8,16,8,4,4,2,8,4,16,1,1,4,1,1,1,1,1,1,4,12,4,8,4,4,4,4,4,4,16,4,16,16,16,4,2,2,3,1,2,1,1,2,1,1,2,1,3,1,1,2,16,1,1,1,1,1,1,1,1,1,2,16,1,1,2,1,2,1,1,8,16,8,16,16,4,4,8,16,16,4,4,2,2,2,2,2,8,2,2,2,2,1,2,2,8,1,2,2,2,2,2,2,8,2,2,4,1,4,4,4,4,4,8,8,1,1,1,1,1,4,1,1,4,4,2,1,2,1,8,2,2,4,1,16,4,16,4,1,1,8,4,1])
theorem ok254 : check dd254 yy254 7 pf254 := by decide +kernel
theorem good254 : Passes dd254 yy254 7 := checkSound (by intro z h;simp only [dd254,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf254 ok254
def pf255 : Proof := (.done [1,1,1,1,1,4,16,4,1,4,4,2,1,8,1,8,2,1,1,16,4,1,4,8,4,4,1,1,1,3,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,2,1,1,2,1,2,1,8,2,16,16,2,2,2,2,8,4,1,1,1,1,1,1,1,1,4,4,4,1,1,2,2,4,2,2,1,4,2,4,4,8,2,8,4,2,2,4,1,2,1,1,2,2,2,2,8,2,2,2,2,2,2,6,2,4,4,4,4,2,2,2,4,4,4,8,2,2,1,1,1,1,1,4,1,4,1,1,8,8,1,8,4,8,1,1,1,1,1,8,8,8,8,8,2,8,8,8,2,2,2,2,1,4,8,16])
theorem ok255 : check dd255 yy255 7 pf255 := by decide +kernel
theorem good255 : Passes dd255 yy255 7 := checkSound (by intro z h;simp only [dd255,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf255 ok255
#print axioms good255
end Quick
