import CheckHeavy
import ScreenGroup24
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf192 : Proof := (.done [4,4,4,2,2,4,4,4,4,4,1,1,8,2,2,2,2,2,2,2,2,2,2,2,2,2,16,2,2,16,2,16,4,2,2,2,2,4,4,8,2,2,4,2,2,2,2,2,2,8,8,8,16,8,8,8,8,2,2,1,2,2,1,1,3,1,2,1,1,1,16,16,16,2,2,8,2,1,16,1,1,1,1,1,16,2,2,2,2,18,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,1,2,4,4,1,2,1,1,2,2,1,16,16,16,8,1,1,1,1,1,1,1,8,1,1,1,1,1,2,16,8,1,8,8,4,1,4,16,1,4,1,1,1,2,1,1,1,2,1,1,16,1,8,2,2,2,8,2,2,8,8,1,2,2,1,1,1,16,16,16,1,2,2,1,1,1,1,1,8,8,1,1,1,1,1,8])
theorem ok192 : check dd192 yy192 7 pf192 := by decide +kernel
theorem good192 : Passes dd192 yy192 7 := checkSound (by intro z h;simp only [dd192,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf192 ok192
def pf193 : Proof := (.done [1,3,1,1,2,1,8,1,8,1,1,2,16,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,8,1,1,1,1,8,8,2,2,1,1,1,1,2,1,1,1,2,2,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,8,24,8,8,8,8,8,1,1,3,1,1,2,4,1,2,2,1,1,8,1,1,1,2,1,8,1,1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,16,1,2,1,1,2,2,1,8,1,1,1,4,4,4,32,4,1,4,4,20,4,4,4,4,2,4,4,2,2,8,4,4,1,4,2,8,1,1,1,1,4,1,1,1,1,1,1,4,4,4,2,2,4,4,1,4,4,4,4,16,4,4,4,4,1,16,2,6,2,2,2,2,2,8,1,2,2,2,2,32,1,1,1,1,32,1,4,1,8,8,1,16,4,2,4,2,2,16,4,2,2,1,2,8,2,8,8,8,1,2,1,2,2,1,4,4,4,1,2,2,32,2,1,2,2,2,8,1,1,1,4,4,1,1,2,1,4,2,2,4,2,2,4,4,4,8,8,8,8,8,8,8,8,2,8,8,8,16,8,1,8,8,8,1,1,1,1,8,8,1,2,2,1,1,8,1,1,1,4,1,1,1,8,8,4,8,4,8,8,8,4,4,16,8,2,8,2,2,4,8,4,4,4,4,4,4,4,4,4,2,4,8,8])
theorem ok193 : check dd193 yy193 7 pf193 := by decide +kernel
theorem good193 : Passes dd193 yy193 7 := checkSound (by intro z h;simp only [dd193,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf193 ok193
def pf194 : Proof := (.done [4,8,4,1,2,2,4,8,8,4,8,4,4,4,4,1,8,1,4,4,4,8,4,2,4,1,8,8,8,8,1,4,4,8,4,1,1,4,2,4,2,1,2,2,2,2,2,2,1,4,2,2,4,2,2,2,2,2,2,2,2,4,2,2,2,2,1,2,8,2,1,1,2,2,2,2,2,2,1,1,8,4,1,2,1,1,1,2,1,1,8,1,8,2,2,1,2,8,1,4,1,1,1,2,1,2,2,2,1,1,2,2,1,2,1,2,2,2,2,2,2,2,2,2,1,2,2])
theorem ok194 : check dd194 yy194 7 pf194 := by decide +kernel
theorem good194 : Passes dd194 yy194 7 := checkSound (by intro z h;simp only [dd194,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf194 ok194
def pf195 : Proof := (.done [4,4,2,16,1,1,1,1,2,2,2,2,2,2,2,8,4,4,1,2,2,2,2,4,2,1,1,1,4,8,1,1,1,1,1,4,4,4,1,4,4,4,4,4,1,1,4,4,1,1,8,1,1,1,1,4,8,2,2,2,2,2,8,4,2,2,2,2,4])
theorem ok195 : check dd195 yy195 7 pf195 := by decide +kernel
theorem good195 : Passes dd195 yy195 7 := checkSound (by intro z h;simp only [dd195,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf195 ok195
def pf196 : Proof := (.done [4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,2,1,1,1,1,1,4,2,4,4,4,1,4,1,4,4,2,4,2,4,4,4,4,2,2,2,1,1,1,2,2,2,2,2,4,1,1,2,2,1,2,2,1,4,2,1,2,2,2,2,2,2,2,2,2,2,2,1,4,1,1,1,2,2,2,2,2])
theorem ok196 : check dd196 yy196 7 pf196 := by decide +kernel
theorem good196 : Passes dd196 yy196 7 := checkSound (by intro z h;simp only [dd196,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf196 ok196
def pf197 : Proof := (.done [1,1,1,1,1,1,1,2,2,4,2,2,2,1,1,1,1,4,4,2,4,4,2,2,4,2,1,1,4,2,2,1,1,1,1,4,2,1,1,2,1,1,2,4,2,2,2,2,1,2,2,2,2,2,4,2])
theorem ok197 : check dd197 yy197 7 pf197 := by decide +kernel
theorem good197 : Passes dd197 yy197 7 := checkSound (by intro z h;simp only [dd197,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf197 ok197
def pf198 : Proof := (.done [16,2,1,1,2,2,16,32,2,32,2,10,2,2,2,2,2,2,2,2,2,2,1,1,1,2,1,1,16,8,16,16,2,2,1,2,2,2,2,1,3,2,1,1,1,1,2,1,1,1,2,1,1,2,2,8,8,8,1,8,8,4,4,4,4,4,1,4,1,8,2,4,8,1,16,2,1,2,16,1,8,8,4,8,10,2,2,8,8,2,2,8,4,4,4,2,4,2,2,2,2,1,2,2,8,2,2,2,2,2,16,2,4,1,16,4,4,4,4,16,4,4,4,2,1,1,4,8,4,1,2,2,32,4,4,2,4,4,4,4,4,4,4,4,4,2,1,1,4,8,2,2,1,16,16,16,2,16,8,1,1,16,16,16,1,2,4,2,32,3,1,1,1,1,16,1,16,1,2,1,1,2,1,1,1,8,2,16,8,8,8,16,8,4,2,4,4,2,8,4,12,4,4,4,4,4,4,4,4,1,8,4,4,1,4,1,16,1,2,2,1,2,4,1,2,2,1,1,4,1,4])
theorem ok198 : check dd198 yy198 7 pf198 := by decide +kernel
theorem good198 : Passes dd198 yy198 7 := checkSound (by intro z h;simp only [dd198,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf198 ok198
def pf199 : Proof := (.done [1,2,2,2,2,2,2,2,4,1,2,2,4,4,4,2,2,8,2,8,4,1,1,4,1,2,2,4,4,1,4,1,2,1,4,1,1,1,1,2,2,8,2,4,4,4,2,2,4,4,2,4,4,4,8,8,8,4,2,4,1,4,8,1,4,4,1,4,8,4,4,4,1,8,1,8,1,1,1,1,8,8,4,8,8,1,8,8,4,8,8,1])
theorem ok199 : check dd199 yy199 7 pf199 := by decide +kernel
theorem good199 : Passes dd199 yy199 7 := checkSound (by intro z h;simp only [dd199,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf199 ok199
#print axioms good199
end Quick
