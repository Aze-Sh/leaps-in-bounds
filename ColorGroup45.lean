import CheckHeavy
import ScreenGroup45
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf360 : Proof := (.done [2,4,4,2,2,4,2,2,2,2,16,4,4,4,4,4,2,1,4,2,4,4,4,2,2,2,8,8,4,2,8,2,2,2,4,2,2,2,4,2,1,1,4,2,2,2,2,16,1,1,4,4,4,8,8,8,8,4,4,4,4,8,16,2,4,4,16,1,1,1,2,1,2,2,1,1,16,8,1,4,1,4,4,1,1,8,1,1,1,8,8,8,8,8,1])
theorem ok360 : check dd360 yy360 7 pf360 := by decide +kernel
theorem good360 : Passes dd360 yy360 7 := checkSound (by intro z h;simp only [dd360,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf360 ok360
def pf361 : Proof := (.done [4,4,4,4,4,4,4,1,4,1,4,4,2,2,2,8,2,2,4,2,4,4,2,4,4,4,8,1,8,8,4,2,2,8,2,4,4,4,4,4,8,4,8,4,4,4,4,2,4,4,1,2,2,1,3,1,1,2,1,2,1,1,2,1,1,1,2,2,1,2,1,1,1,1,1,1,8,4,2,2,1,1,1,1,1,1,1,1,2,1,4,4,2,2,2,2,4,2,2,4,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,8,2,1,1,2,8,4,2,4,2,1,1,1,1,1,1,1,1,4,8,1,8,4,1,2,2,1,1,1,1,1,8,1,1,2,2,1,1,1,1,2,1,2,1,1,8])
theorem ok361 : check dd361 yy361 7 pf361 := by decide +kernel
theorem good361 : Passes dd361 yy361 7 := checkSound (by intro z h;simp only [dd361,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf361 ok361
def pf362 : Proof := (.done [1,2,2,2,2,2,2,4,4,4,4,4,2,4,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4,2,4,4,4,4,4,2,4,4,4,2,2,4,2,2,2,2,4,4,2,1,2,1,1,4,2,2,1,1,1,2,1,8,2,2,2,4,2,16,16,4,2,1,1,1,4,4,2,2,1,2,8,8,1,2,8,4,4,2,4,2,4,8,1,4,4,4,4,4,8,4,8,1,1,1,1,1,1,8,1,1,8,1,1,1,1,8,16,2,2,8,8,8,1,8,8,8,1,8,1,1,1,2,1,8,1,8,8,8,8,1,1,1,8,1,1,1,4,2,4,8,8,2,1,1,8,1,1,1,2,2,2,1,8,1,4,1,2,1,4,1,1,2,8,2,8,4,4,2,2,2,4,8,1,4,1,8,8,8])
theorem ok362 : check dd362 yy362 7 pf362 := by decide +kernel
theorem good362 : Passes dd362 yy362 7 := checkSound (by intro z h;simp only [dd362,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf362 ok362
def pf363 : Proof := (.done [4,1,4,4,4,1,1,4,1,4,4,4,4,1,2,2,2,2,2,2,2,2,2,2,1,3,2,1,2,2,1,2,2,1,2,1,2,2,1,2,2,2,16,16,2,2,4,4,1,3,1,2,2,2,2,1,2,2,2,2,8,1,8,8,8,2,16,4,1,1,1,8,8,8,1,1,8,8,4,16,4,2,1,16,1,1,1,2,2,1,16,16,16,1,1,3,2,2,1,2,2,1,2,1,2,2,2,1,4,16,8,1,2,2,2,2,2,16,1,1,8,8,8,1,8,16,1,1,1,8,1,1])
theorem ok363 : check dd363 yy363 7 pf363 := by decide +kernel
theorem good363 : Passes dd363 yy363 7 := checkSound (by intro z h;simp only [dd363,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf363 ok363
def pf364 : Proof := (.done [1,1,2,2,1,1,1,1,1,1,1,2,2,2,1,1,1,2,1,1,1,1,2,1,1,4,4,8,2,1,4,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,4,2,2,2,4,2,2,2,2,2,1,2,1,4,4,4,4,1,1,1,2,1,4,4,1,4,2,2,1,4,4,4,4,4])
theorem ok364 : check dd364 yy364 7 pf364 := by decide +kernel
theorem good364 : Passes dd364 yy364 7 := checkSound (by intro z h;simp only [dd364,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf364 ok364
def pf365 : Proof := (.done [1,1,4,1,1,1,2,2,2,1,1,4,2,2,2,4,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,2,1,1,1,1,1,4,4,4,1,1,1,4,1,2,2,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,2,2,2,2,2,2,2,2,2,1,4,1,2,2,2,2,1,2,2,4,2,2,1,1,2,2,2,1,1,1,1,2,2,2,2,2,2,2,2])
theorem ok365 : check dd365 yy365 7 pf365 := by decide +kernel
theorem good365 : Passes dd365 yy365 7 := checkSound (by intro z h;simp only [dd365,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf365 ok365
def pf366 : Proof := (.done [1,1,1,1,1,8,1,2,2,4,1,2,8,2,8,8,2,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,1,4,1,8,1,1,2,4,4,1,1,4,4,4,4,2,2,4,1,4,2,1,1,4,1,1,4,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,4,2,2,2,2,2,2,2,2,2,2,4,4,1,4,2,2,2,2,2,2,2,2,4,2,2,2,2,2,2,8,1,1,4,1,1,2,2,2,2,4,1,4,4,2,2,2])
theorem ok366 : check dd366 yy366 7 pf366 := by decide +kernel
theorem good366 : Passes dd366 yy366 7 := checkSound (by intro z h;simp only [dd366,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf366 ok366
def pf367 : Proof := (.done [2,4,1,1,4,2,1,2,2,2,2,2,2,2,2,4,2,2,2,2,2,2,2,1,2,4,8,8,2,1,8,1,2,2,2,8,1,2,2,1,8,4,2,2,8,4,1,2,4,1])
theorem ok367 : check dd367 yy367 7 pf367 := by decide +kernel
theorem good367 : Passes dd367 yy367 7 := checkSound (by intro z h;simp only [dd367,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf367 ok367
#print axioms good367
end Quick
