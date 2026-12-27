import CheckHeavy
import ScreenGroup44
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf352 : Proof := (.done [4,16,1,1,4,8,8,2,8,16,16,2,2,2,2,2,2,2,2,16,2,2,2,2,1,16,8,9,1,1,8,16,1,1,16,1,1,3,1,1,3,1,1,2,2,2,2,2,2,1,3,1,3,1,1,3,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,2,16,2,2,1,8,1,1,2,1,8,16,1,3,4,1,4,1,2,1,1,1,16,1,2,10,2,2,2,2,2,8,2,1,1,1,2,2,2,2,1,1,2,2,1,2,1,1,2,2,1,2,2,2,2,2,1,1,1,1,2,2,2,2,8,16,16,16,1,8,1,2,1,1,1,1,1,1,4,1,2,1,1,2,4,8,8,8,8,8,8,16,4,8,2,4,4,4,4,8,8,16,2,2,1,4,8,8,1,8,4,4,2,2,4,2,2,2,2,16,2,2,4,4,2,4,8,4,1,4,4,4,1,1,8,8,2,2,2,1,2,2,2,2,8,8,8,1,4,1,4,4,4,4,16,2,1,1,1,1,4,8,8,16,8,8,8,2,2,2,2,8,2,2,1,8,2,2,1,2,2,4,2,8,8,8,8,8,4,8,1])
theorem ok352 : check dd352 yy352 7 pf352 := by decide +kernel
theorem good352 : Passes dd352 yy352 7 := checkSound (by intro z h;simp only [dd352,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf352 ok352
def pf353 : Proof := (.done [2,2,2,1,3,1,1,1,2,1,1,2,2,2,2,2,2,1,4,2,2,2,2,2,2,2,2,2,2,1,3,1,1,1,1,2,2,2,1,2,1,16,2,4,2,2,2,2,2,2,18,16,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,2,2,8,1,8,8,1,1,2,16,16,2,8,8,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,4,4,4,1,2,1,4,4,16,16,16,2,2,1,1,16,4,1,4,4,16,2,2,4,8,4,16,4,8,2,2,2,2,8,2,2,2,2,8,2,1,1,8,8,2,16,2,16,16,2,2,2,2,4,8,8,8,8,8,8,4,16,4,4,1,4])
theorem ok353 : check dd353 yy353 7 pf353 := by decide +kernel
theorem good353 : Passes dd353 yy353 7 := checkSound (by intro z h;simp only [dd353,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf353 ok353
def pf354 : Proof := (.done [4,4,4,1,1,1,4,1,4,4,1,2,1,1,1,1,1,1,1,4,16,4,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,2,2,1,2,1,4,1,1,2,2,4,8,2,1,16,16,1,8,8,4,4,4,4,4,4,2,8,2,8,8,4,8,2,8,16,1,4,4,4,4,4,4,4,8,8,8,2,2,2,8,4,8,8,8,2,2,4,4,4,2,4,16,4,16,1,2,8,4,8,4,2,4,4,1,1,1,1,1,4,1,1,1,1,4,16,1,16,2,4,2,8,8,8,2,2,16,2,8,2])
theorem ok354 : check dd354 yy354 7 pf354 := by decide +kernel
theorem good354 : Passes dd354 yy354 7 := checkSound (by intro z h;simp only [dd354,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf354 ok354
def pf355 : Proof := (.done [1,1,1,1,1,1,16,1,1,4,1,1,1,1,1,1,1,1,1,1,4,1,16,8,16,16,16,2,4,16,16,8,16,4,16,16,16,2,4,4,4,2,2,1,1,1,2,2,2,2,2,1,1,1,3,2,1,8,1,1,2,2,1,1,1,8,8,8,1,8,1,8,1,1,2,8,1,1,1,1,8,1,8,1,1,3,1,2,1,2,1,1,1,2,8,2,1,2,2,1,1,16,8,8,4,4,4,16,16,2,2,4,4,4,4,4,4,4,4,4,4,16,2,4,2,16,2,16,2,16,2,2,4,4,16,16,2,2,2,2,2,2,2,2,2,2,2,2,2,8,8,8,1,1,2,2,4,1,1,1,1,16,1,2,32,1,16,4,16,32,32,2,16,8,1,8,1,4,8,8,16,16])
theorem ok355 : check dd355 yy355 7 pf355 := by decide +kernel
theorem good355 : Passes dd355 yy355 7 := checkSound (by intro z h;simp only [dd355,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf355 ok355
def pf356 : Proof := (.done [8,8,8,8,2,2,8,8,2,2,2,2,4,8,4,4,1,4,4,4,4,16,8,8,8,16,8,2,2,16,2,2,2,2,1,1,16,16,16,16,1,4,4,1,1,1,4,8,2,2,2,2,2,8,8,8,8,2,2,2,2,2,2,1,2,2,2,2,32,2,8,1,1,2,2,2,2,2,2,2,1,2,2,2,4,4,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,1,3,1,1,1,1,1,1,2,16,2,1,8,8,8,8,2,1,3,1,1,1,1,1,2,1,16,1,16,1,8,4,8,1,3,1,1,1,2,4,2,2,1,1,2,4,4,4,8,16,4,16,16,8,2,3,1,16,2,2,1,1,2,16,2,16,1,3,1,1,2,1,1,1,2,2,1,3,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,16,16,16,2,16,2,1,16,1,16,8,1,1,1,1,16,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,8,2,1,1,2,2,1,1,1,1,1,8,8,8,1,1,1,1,1,16,8,1,8,1,1,2,1,1,16,1,1])
theorem ok356 : check dd356 yy356 7 pf356 := by decide +kernel
theorem good356 : Passes dd356 yy356 7 := checkSound (by intro z h;simp only [dd356,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf356 ok356
def pf357 : Proof := (.done [2,2,2,4,4,4,2,2,2,2,1,2,2,1,2,2,2,4,4,2,2,1,8,4,8,4,1,1,1,2,2,2,2,4,4,1,2,4,2,1,2,4,1,1,2,4,2,1,1,1,1,1,1,1,4,4,4,8,4,2,1])
theorem ok357 : check dd357 yy357 7 pf357 := by decide +kernel
theorem good357 : Passes dd357 yy357 7 := checkSound (by intro z h;simp only [dd357,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf357 ok357
def pf358 : Proof := (.done [4,4,4,1,1,4,4,4,1,1,2,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,4,4,2,2,2,1,3,1,1,1,4,4,1,4,1,1,1,2,2,2,3,1,2,2,16,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,16,2,2,1,8,8,8,1,2,1,8,8,16,2,8,2,2,8,8,2,8,8,8,8,8,1,2,1,8,2,3,1,1,2,2,2,1,1,1,1,1,3,1,3,1,2,3,1,1,1,2,1,1,1,1,1,2,1,2,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,8,2,2,1,1,8,8,1,1,1,8,8,8,8,1,1,1,1,1,8,8,1,1,1,2,8,8,8,1,1,8,1,1,1,1,4,4,4,1,1,1,1,4,4,1,1,1,1,1,1,4,1,4,1,4,4,2,1,1,8,2,1,4,4,4,4,4,1,1,1,4,1,1,16,8,1,1,1,1,8,8])
theorem ok358 : check dd358 yy358 7 pf358 := by decide +kernel
theorem good358 : Passes dd358 yy358 7 := checkSound (by intro z h;simp only [dd358,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf358 ok358
def pf359 : Proof := (.done [1,4,2,2,8,2,4,1,1,1,1,1,1,1,1,2,1,2,1,1,1,2,2,4,4,1,1,2,2,1,1,1,1,2,1,1,2,1,2,4,4,2,1,4,4,4,4,4,4,4,2,2,2,2,2,2,2,1,1,2,2,2])
theorem ok359 : check dd359 yy359 7 pf359 := by decide +kernel
theorem good359 : Passes dd359 yy359 7 := checkSound (by intro z h;simp only [dd359,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf359 ok359
#print axioms good359
end Quick
