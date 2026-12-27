import CheckHeavy
import ScreenGroup46
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf368 : Proof := (.done [4,1,2,4,1,1,1,4,4,2,1,2,4,1,1,4,4,4,2,1,4,1,2,1,4,1,2,1,2,4,2,2,1,1,1,1,4,2,1,4,1,1,2,2,2,2,2,1,4,1,1,1,1,2,2,1,4,4,2,2,2,1,1,2,4,1,1,8,2,1,1,1,2,4,1,2])
theorem ok368 : check dd368 yy368 7 pf368 := by decide +kernel
theorem good368 : Passes dd368 yy368 7 := checkSound (by intro z h;simp only [dd368,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf368 ok368
def pf369 : Proof := (.done [16,2,2,1,8,1,4,8,4,4,2,1,4,4,1,2,1,1,2,2,4,8,4,4,4,8,8,8,4,8,2,4,4,4,2,4,2,1,1,2,2,2,2,2,2,4,2,2,1,8,8,8,1,2,2,1,1,1,1,1,1,1,2,8,4,4,4,4,4,4,1,1,1,1,2,2,2,2,1,2,2,2,2,2,2,2,2,1,2,2,2,2,4,2,8,1,4,1,2,2,2,1,8,8,16,8,2,8,8,8,8,2,8,4,1])
theorem ok369 : check dd369 yy369 7 pf369 := by decide +kernel
theorem good369 : Passes dd369 yy369 7 := checkSound (by intro z h;simp only [dd369,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf369 ok369
def pf370 : Proof := (.done [1,2,2,2,4,2,4,1,1,2,2,1,1,2,1,4,2,1,2,1,1,1,4,4,4,8,2,2,2,4,2,8,2,8,4,4,2,4,2,2,2,4,4,4,4,4,4,4,4,2,2,1,1,1,1,1,1,2,1,4,4,2,4,4,8,1,1,2,1,8,1,1,1,1,1,1,2,1,1,4,1,2,1,1,1,1,3,1,2,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,2,8,2,1,1,1,1,1,1,2,1,8,4,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem ok370 : check dd370 yy370 7 pf370 := by decide +kernel
theorem good370 : Passes dd370 yy370 7 := checkSound (by intro z h;simp only [dd370,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf370 ok370
def pf371 : Proof := (.done [8,8,8,8,8,8,8,8,8,8,16,1,8,8,2,8,8,4,8,2,8,4,4,2,4,2,2,4,2,6,2,2,2,4,4,4,4,4,2,2,4,4,4,4,8,2,2,2,4,4,2,2,4,4,2,2,4,4,4,4,4,2,4,1,1,1,1,2,2,8,1,1,8,3,1,2,1,8,16,1,2,1,8,2,2,1,1,2,2,4,2,4,16,4,4,2,2,2,2,2,2,2,2,6,4,2,2,2,16,2,2,4,2,8,1,1,8,16,2,6,4,2,8,8,2,2,2,2,2,2,1,4,2,2,2,2,16,4,2,8,8,1,8,1,1,1,3,1,2,1,1,1,1,8,8,16,1,1,8,2,2,16,16,16,4,2,1,16,2,8,1,1,1,1,4,4,4,4,4,4,2,16,4,8,1,8,2,16,4,2,16,2,2,8,16])
theorem ok371 : check dd371 yy371 7 pf371 := by decide +kernel
theorem good371 : Passes dd371 yy371 7 := checkSound (by intro z h;simp only [dd371,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf371 ok371
def pf372 : Proof := (.done [2,8,8,2,2,2,4,12,8,4,4,4,2,4,4,4,4,8,4,4,2,2,4,4,2,2,4,2,2,2,2,2,2,1,1,2,4,2,2,2,1,2,2,1,1,1,4,4,4,1,4,4,4,2,6,4,4,4,2,2,4,2,4,1,1,3,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,4,4,4,2,2,2,4,2,2,2,4,4,4,2,2,1,2,1,1,1,4,2,2,8,2,2,4,2,2,4,4,2,2,4,4,1,1,1,2,2,2,2,2,2,2,2,8,8,8,1,4,1,8,1,8,8,8,8,1,1,4,8,8,4,4,4,1,1,1,1,1,1,8,4,1,1,1,1,1,1,1,8,4,2,4,1,2])
theorem ok372 : check dd372 yy372 7 pf372 := by decide +kernel
theorem good372 : Passes dd372 yy372 7 := checkSound (by intro z h;simp only [dd372,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf372 ok372
def pf373 : Proof := (.done [4,4,4,4,8,4,4,4,1,1,4,1,4,1,8,2,16,1,1,1,16,4,16,1,1,8,12,4,8,8,8,8,8,8,4,8,8,8,8,1,8,4,4,8,8,8,2,2,8,4,4,8,2,2,4,4,4,8,4,8,4,4,4,4,8,4,4,4,4,4,4,4,4,4,8,16,8,8,8,8,16,2,8,2,2,1,2,1,1,8,1,4,4,4,1,4,1,4,12,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,12,4,4,4,4,8,8,4,4,4,4,4,1,4,4,2,1,16,16,2,2,2,2,2,4,2,4,2,10,2,2,2,2,2,10,2,2,2,8,2,10,2,2,2,2,8,2,2,10,2,2,2,2,8,2,2,2,8,2,2,16,2,2,4,2,2,2,8,2,2,2,2,2,2,2,16,2,2,2,2,2,2,4,2,8,2,2,2,2,2,8,2,6,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,4,2,10,2,2,2,2,2,2,2,2,2,8,2,2,8,2,4,4,2,2,2,2,8,8,2,2,4,16,2,4,4,2,2,2,2,1,1,3,1,2,1,1,1,1,16,2,1,2,1,2,1,2,1])
theorem ok373 : check dd373 yy373 7 pf373 := by decide +kernel
theorem good373 : Passes dd373 yy373 7 := checkSound (by intro z h;simp only [dd373,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf373 ok373
def pf374 : Proof := (.done [4,8,4,12,4,4,4,4,12,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,8,8,16,8,8,8,8,8,8,8,4,12,4,4,8,4,4,8,8,8,4,4,4,8,8,8,16,8,8,8,16,16,16,16,16,8,8,4,8,4,16,16,16,16,8,8,8,2,1,8,1,4,8,4,2,32,1,1,4,4,2,2,2,2,2,2,2,2,4,4,4,8,4,2,4,8,2,2,4,2,8,16,8,8,16,16,8,4,1,4,4,4,8,4,8,1,1,1,32,17,16,1,32,32,32,32,32,1,8,4,2,1,1,1,16,32,32,32,32,1,1,1,1,16,4,8,1,1,1,4,16,16,8,4,4,8,8,16,32,16,16,8,8,2,8,16,32,40,8,8,8,8,32,32,2,8,4,8,32,16,16,8,8,8,8,2,8,8,2,32,1,1,2,1,1,2,1,1,1,1,2,18,2,2,2,1,2,1,2,2,2,1,1,2,1,1,2,2,2,32,1,2,1,1,2,1,32,17,1,16,1,1,1,16,1,1,1,1,3,1,1,32,2,1,1,16,1,1,2,16,1,2,18,2,2,2,2,2,2,2,2,2,2,2,2,2,16,2,16,2,2,8,2,2,2,16,16,2,16,16,2,32,2,2,2,2,16,2,2,16,2,4,2,2,4,16,8,1,1,1,1,8,8,32,1,1,1,2,1,1,1,32,1,1,1,1,2,1,1,2,2,32,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,16,4,1,4,4,32,1,4,1,4,32,32,4,32,4,4,8,16,1,2,1,32,3,1,1,1,2,32,1,2,1,4,4,32,1,1,1,32,1,1,1,1,1,16,1,1,2,2,4,2,32,2,8,1,1,1,1])
theorem ok374 : check dd374 yy374 7 pf374 := by decide +kernel
theorem good374 : Passes dd374 yy374 7 := checkSound (by intro z h;simp only [dd374,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf374 ok374
def pf375 : Proof := (.done [2,2,2,4,32,2,16,32,1,1,4,4,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,4,8,4,8,2,2,2,16,2,2,16,2,2,2,2,2,2,8,16,2,1,2,1,2,8,2,2,2,16,2,4,8,4,4,4,4,8,4,4,8,2,8,8,4,4,16,4,4,16,16,4,1,8,1,2,2,2,2,8,2,2,2,2,1,1,1,1,8,1,4,4,4,4,1,4,1])
theorem ok375 : check dd375 yy375 7 pf375 := by decide +kernel
theorem good375 : Passes dd375 yy375 7 := checkSound (by intro z h;simp only [dd375,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf375 ok375
#print axioms good375
end Quick
