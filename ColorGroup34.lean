import CheckHeavy
import ScreenGroup34
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf272 : Proof := (.done [4,1,8,4,4,4,4,4,4,4,8,2,2,2,2,2,2,2,2,2,1,4,4,4,4,4,2,4,4,4,4,4,4,4,4,2,8,1,8,1,4,2,8,1,1,1,4,1,4,4,1,4,1,4,1,1,2,4,2,2,4,2,1,1,1,1,1,1,1,1,2,8,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,8,1,1,1,1,1,1,8,8,8,1,8,8,1,8,8,8,8,1,1,8,1,1,1,1,8,1,8,8,8,1,4,5,1,1,1,4,1,1,1,1,8,3,8,1,1,1,1,9,1,1,8,4,1,1,1,1,1,1,4,1,1,1,1,8,9,1,1,1,1,1,1,1,1,8,8,1,4,1,8,1,8,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,8,8,8,1,8,8,1,1,8,8,8,1,2,2,8,8,8,2,1,8,1,4,1,1,1,2,1,4,1,1,4,8,2,1,5,1,1,1,1,1,1,4,4,4,4,1,1,1,1,8,8,8,8,8,2,2,1,1,1,1,1,1,1,1,8,8,8,1,8,1,1,1,1,1,1,1,8,8,8,1,1,1,8,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,2,1,1])
theorem ok272 : check dd272 yy272 7 pf272 := by decide +kernel
theorem good272 : Passes dd272 yy272 7 := checkSound (by intro z h;simp only [dd272,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf272 ok272
def pf273 : Proof := (.done [2,2,2,4,4,4,8,1,2,2,8,4,4,2,4,4,1,1,4,4,8,8,8,8,8,4,1,1,1,4,4,8,8,8,4,1,2,1,2,4,1,1,1,1,1,1,1,2,2,2,2,2,8,2,2,2,2,2,4,4,4,1,1,1,1,1,1,1,1,1,2,4,2,2,2,2,2,2,2,1,2,1,2,2,4,8,8,4,2,2,1,1,1,1,2,4,4,4,4,2])
theorem ok273 : check dd273 yy273 7 pf273 := by decide +kernel
theorem good273 : Passes dd273 yy273 7 := checkSound (by intro z h;simp only [dd273,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf273 ok273
def pf274 : Proof := (.done [1,1,4,1,1,1,4,4,1,1,4,1,1,2,2,2,2,2,2,1,1,2,2,2,1,1,2,2,2,2,2,2,1,2,2,4,1,2,2,4,4,1,4,1,2,2,4,1,4,2,2,2,4,1,1,1,1,2])
theorem ok274 : check dd274 yy274 7 pf274 := by decide +kernel
theorem good274 : Passes dd274 yy274 7 := checkSound (by intro z h;simp only [dd274,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf274 ok274
def pf275 : Proof := (.done [4,4,1,4,1,4,8,4,1,1,1,1,1,1,8,1,4,4,8,1,4,2,2,8,4,2,2,2,2,1,2,2,2,4,1,2,2,2,2,2,2,1,1,4,1,2,1,4,4,1,2,2,2,2,2,1,1,1,1,2,2,2,2,2,2,2,2,2,4,2,2,2,1,2,2,2,2,1,1,8,2,2,2,2,2,8,2,2,2])
theorem ok275 : check dd275 yy275 7 pf275 := by decide +kernel
theorem good275 : Passes dd275 yy275 7 := checkSound (by intro z h;simp only [dd275,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf275 ok275
def pf276 : Proof := (.done [1,1,4,4,2,1,2,1,1,1,1,1,1,1,1,1,4,1,1,2,1,1,2,1,1,1,1,1,2,2,2,1,2,2,1,4,2,2,2,2,1,2,1,2,2])
theorem ok276 : check dd276 yy276 7 pf276 := by decide +kernel
theorem good276 : Passes dd276 yy276 7 := checkSound (by intro z h;simp only [dd276,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf276 ok276
def pf277 : Proof := (.done [4,4,1,1,1,1,1,4,8,1,2,2,2,8,2,4,1,4,1,1,1,1,1,1,1,1,2,2,1,1,2,2,4,2,4,2,4,2,1,1,2,4,2,4,1,4,4,2,2,2,2,2,2,2,2,2,2,2,1,4,1,1,1,2,2,2,4,2,2,2,2,2,2,2,1,1,1,2,2,2,1,2,2,2])
theorem ok277 : check dd277 yy277 7 pf277 := by decide +kernel
theorem good277 : Passes dd277 yy277 7 := checkSound (by intro z h;simp only [dd277,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf277 ok277
def pf278 : Proof := (.done [2,1,4,1,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1,1,1,1,1,1,2,1,2,2,4,2,2,1,1,1,1,1,1,2,2,2,2,2])
theorem ok278 : check dd278 yy278 7 pf278 := by decide +kernel
theorem good278 : Passes dd278 yy278 7 := checkSound (by intro z h;simp only [dd278,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf278 ok278
def pf279 : Proof := (.done [16,4,4,16,2,2,1,8,1,1,2,2,2,2,2,2,4,2,3,1,1,1,1,2,1,2,2,2,1,2,2,2,2,4,2,3,1,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,16,2,2,2,1,1,1,3,2,16,1,16,2,1,16,16,16,16,16,16,16,1,16,1,2,4,4,4,1,2,10,2,2,2,8,4,2,4,4,4,8,16,16,16,16,4,1,1,1,1,2,8,1,2,2,4,2,2,1,2,16,1,1,2,4,4,4,1,4,2,4,12,4,4,4,4,4,4,12,4,8,8,8,2,8,8,8,4,8,2,2,4,2,1,8,4,2,4,8,4,2,4,2,2,2,2,4,1,2,1,1,8,2,2,4,4,4,8,4,8,4,4,4,4,2,1,4,8,16,1,4,1,8,1,1,1,4,4,4,4,1,16,16,1,4,4,2,16,16,8,16,16,8,16,4,8,16,16,8,8,16,16,16,16,4,8,1,4,2,2,2,1,1,1,2,2,2,16,1,2,8,2,3,1,2,2,1,1,1,1,1,1,2,16,1,2,1,1,2,16,2,2,16,16,2,2,16,2,16,4,4,8,2,8,8,1,2,1,16,16,1,2,2,1,2,1,1,4,2,2,2,2,2,4,4,8,8,4,1,1,1,1,1,4,8,2,1,16,16,2,4,4,4,4,4,1,4,4,8,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1])
theorem ok279 : check dd279 yy279 7 pf279 := by decide +kernel
theorem good279 : Passes dd279 yy279 7 := checkSound (by intro z h;simp only [dd279,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf279 ok279
#print axioms good279
end Quick
