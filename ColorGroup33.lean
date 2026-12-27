import CheckHeavy
import ScreenGroup33
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf264 : Proof := (.done [2,2,8,2,8,8,2,2,4,4,4,4,4,4,4,4,8,8,16,8,2,2,2,8,1,8,2,4,4,4,8,2,2,2,2,2,2,16,8,2,2,2,2,2,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,1,4,1,8,4,4,4,4,2,1,8,4,4,4,4,4,4,2,8,8,1,8,4,4,4,4,4,4,16,16,8,16,16,1,1,1,3,1,1,8,8,2,2,8,2,1,1,8,2,4,8,4,1,16,8,8,2,8,8,16,2,2,8,2,2,8,8,8,8,1,1,3,1,1,1,1,2,1,1,2,8,2,8,1,1,8,8,8,4,1,8,2,2,4,4,1,4,4,4,4,4,4,4,4,16,1,2,2,4,4,4,4,1,1,1,1,1,2,8,16,1,1,1,1,1,1,8,2,16])
theorem ok264 : check dd264 yy264 7 pf264 := by decide +kernel
theorem good264 : Passes dd264 yy264 7 := checkSound (by intro z h;simp only [dd264,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf264 ok264
def pf265 : Proof := (.done [4,1,1,1,1,4,4,8,2,1,1,2,1,8,4,1,1,4,2,8,4,8,4,8,8,2,4,2,2,2,8,4,2,2,2,2,4,4,4,4,1,2,2,8,2,2,4,2,1,1,4,8,2,8,2,2,2,2,2,2,4,2,1,1,1,1,2,4,1,2,1,1,1,4,1,1,1,1,1,8,8,8,4,4,4,4,2,2,8,1,2,2,2,4,8,8,1,2,2,2,2,2])
theorem ok265 : check dd265 yy265 7 pf265 := by decide +kernel
theorem good265 : Passes dd265 yy265 7 := checkSound (by intro z h;simp only [dd265,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf265 ok265
def pf266 : Proof := (.done [2,2,4,4,1,2,2,2,4,2,4,2,2,4,2,2,4,1,2,1,1,2,2,1,1,2,4,4,4,4,2,4,2,4,1,2,4,4,2,1,1,16,1,2,2,1,8,4,1,8,8,8,8,8,2,8,4,8,8,4,2,2,8,8,8,8,2,4,8,2,2,8,16,8,8,4,2,2,4,2,1,8,8,1,8,4,8,8,1,4,1,1,1,1,2,1,1,1,1,1,4,1,1,4,8,4,2,1,1,1,8,4,1,1])
theorem ok266 : check dd266 yy266 7 pf266 := by decide +kernel
theorem good266 : Passes dd266 yy266 7 := checkSound (by intro z h;simp only [dd266,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf266 ok266
def pf267 : Proof := (.done [2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,1,1,4,2,2,2,2,2,2,2,2,2,2,4,2,2,2,2,2,4,2,4,4,4,4,1,1,2,1,1,2,4,4,4,4,1,1,8,1,4])
theorem ok267 : check dd267 yy267 7 pf267 := by decide +kernel
theorem good267 : Passes dd267 yy267 7 := checkSound (by intro z h;simp only [dd267,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf267 ok267
def pf268 : Proof := (.done [1,1,4,1,1,4,1,1,1,1,1,1,4,1,1,1,2,4,4,1,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,4,2,4,2,2,1,2,2,2,1,8,8,2,8,2,2,2,1,1,4,2,2,1,1,1,1,2,1,1,4,4,2,2,4,4,1,8,2])
theorem ok268 : check dd268 yy268 7 pf268 := by decide +kernel
theorem good268 : Passes dd268 yy268 7 := checkSound (by intro z h;simp only [dd268,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf268 ok268
def pf269 : Proof := (.done [1,2,2,2,2,2,2,1,1,1,1,4,2,1,1,1,1,1,4,2,2,1,2,2,2,2,1,1,4,2,2,4,2,1,1,4,2,4,4,1,1,1,1,1,1,4,4,2,1,1,1,1,1,2,2,1,2,1,1,4,2,1,1,2,1,4,1])
theorem ok269 : check dd269 yy269 7 pf269 := by decide +kernel
theorem good269 : Passes dd269 yy269 7 := checkSound (by intro z h;simp only [dd269,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf269 ok269
def pf270 : Proof := (.done [2,2,4,4,16,4,2,4,1,1,1,2,1,2,16,4,1,1,1,16,1,4,16,1,1,2,1,2,2,1,1,4,2,1,8,1,8,1,8,2,2,8,24,8,16,8,8,16,8,8,16,4,4,2,2,16,16,2,2,8,1,1,1,3,1,1,2,1,2,2,2,2,1,1,8,8,2,2,1,1,2,2,2,2,2,1,2,2,2,8,2,2,1,1,2,2,1,8,4,2,4,8,8,2,4,1,4,1,1,1,1,4,1,8,8,8,4,1,1,16,1,1,4,4,4,4,4,4,1,8,1,1])
theorem ok270 : check dd270 yy270 7 pf270 := by decide +kernel
theorem good270 : Passes dd270 yy270 7 := checkSound (by intro z h;simp only [dd270,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf270 ok270
def pf271 : Proof := (.done [1,1,1,1,1,1,1,4,1,1,16,2,8,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,8,1,2,8,1,2,8,1,2,2,2,2,1,1,1,1,1,8,16,1,1,2,4,8,4,2,4,2,4,4,4,4,2,2,4,2,10,8,8,2,2,2,2,2,8,2,2,8,2,2,8,8,2,2,2,2,1,4,4,16,16,16,2,2,4,4,4,2,8,8,2,2,8,2,2,8,2,2,2,2,2,16,8,8,8,2,4,1,4,2,2,2,8,8,8,8,8,8,8,2,16,4,2,2,4,2,2,2,16,2,1,16,1,2,4,2,2,2,4,16,2,1,2,2,1,2,1,2,8,8,8,8,8,8,8,8,1,2,8,8,2])
theorem ok271 : check dd271 yy271 7 pf271 := by decide +kernel
theorem good271 : Passes dd271 yy271 7 := checkSound (by intro z h;simp only [dd271,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf271 ok271
#print axioms good271
end Quick
