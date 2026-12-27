import CheckHeavy
import ScreenGroup1
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf8 : Proof := (.done [1,1,1,16,1,1,32,1,2,16,2,2,8,8,8,32,32,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,8,8,8,8,2,8,2,2,2,2,2,2,16,32,32,16,2,2,3,2,1,1,2,2,16,32,1,1,16,16,1,1,1,1,2,2,32,1,1,1,2,32,16,32,2,2,2,2,2,16,16,64,2,4,4,4,2,2,2,2,16,16,16,2,16,16,8,16,16,16,64,2,32,1,1,32,2,16,3,2,1,1,1,1,1,32,16,1,32,1,32,16,2,8,8,8,8,8,32,64,8,8,8,8,16,32,16,16,16,16,1,8,1,1,4,64,64,1,1,1,1,32,1,2,1,1,1,1,1,1,2,2,2,2,16,16,16,16,1,1,2,2,2,2,2,2,2,16,1,1,2,16,32,32,32,32,8,8,1,1,8,8,1,1,16,16,4,1,4,16,16,4,4,1,4,4,1,1,4,16,8,16,2,2,2,8,16,32,32,64,4,2,16,16,64,16,16,1,4,32,2,8,4,16,16,16,32,16,1,1,16,1,8,8,8,8,8,8,1,4,1,4,4,4,8,1,1,2,1])
theorem ok8 : check dd8 yy8 7 pf8 := by decide +kernel
theorem good8 : Passes dd8 yy8 7 := checkSound (by intro z h;simp only [dd8,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf8 ok8
def pf9 : Proof := (.done [8,32,4,8,32,16,32,2,2,1,2,8,16,8,4,4,16,16,16,16,16,16,16,16,1,4,2,2,16,2,4,16,1,4,16,16,2,2,2,2,2,16,1,1,1,1,1,1,8,2,2,8,4,2,4,4,32,4,1,16,16,8,16,2,4,16,4,4,2,2,2,2,16,4,2,8,16,2,2,2,8,4,8,4,1,4,1,4,4,4,4,4,4,4,4,4,8,2,1,8,8,4,8,8,32,8,1,2,2,2,8,16,8,16,16,16,2,16,1,4,4,2,2,2,4,8,8,2,8,4])
theorem ok9 : check dd9 yy9 7 pf9 := by decide +kernel
theorem good9 : Passes dd9 yy9 7 := checkSound (by intro z h;simp only [dd9,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf9 ok9
def pf10 : Proof := (.done [2,4,16,4,4,4,4,4,4,4,4,4,2,8,8,16,16,4,4,4,4,4,4,4,16,8,8,16,16,2,2,2,16,4,4,4,16,4,4,4,2,2,2,4,1,1,4,1,1,4,4,4,4,2,4,4,4,4,4,4,1,1,16,4,16,16,4,4,4,4,2,4,2,2,2,2,4,2,4,2,2,2,2,4,4,4,16,1,8,16,4,4,4,4,1,1,16,32,8,8,16,8,8,8,1,8,1,8,8,2,32,4,32,32,2,2,8,1,8,1,8,8,8,8,4,32,1,4,4,4,2,2,16,2,2,8,2,1,1,4,4,4,1,1,1,1,8,2,4,2,2,2,2,2,8,8,8,8])
theorem ok10 : check dd10 yy10 7 pf10 := by decide +kernel
theorem good10 : Passes dd10 yy10 7 := checkSound (by intro z h;simp only [dd10,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf10 ok10
def pf11 : Proof := (.done [1,1,2,4,2,16,2,2,8,2,4,2,2,2,4,4,2,2,2,8,1,4,2,8,2,2,1,16,4,4,4,4,4,4,4,4,8,8,8,8,8,8,8,8,4,4,2,2,1,8,2,2,1,2,8,2,1,1,4,8,8,4,8,4,8,8,8,16,4,8,1,2,2,2,2,4,2,2,2,4,4,4,16,1,2,2,4,8,2,2,16,4,1,16,16,2,2,8,2,2,8,4,2,2,2,2,8,2,2,8,4,8,8,8,1,1,8,4,2,2,2])
theorem ok11 : check dd11 yy11 7 pf11 := by decide +kernel
theorem good11 : Passes dd11 yy11 7 := checkSound (by intro z h;simp only [dd11,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf11 ok11
def pf12 : Proof := (.done [8,8,8,8,8,8,8,8,2,2,2,2,2,2,2,2,2,2,2,2,8,1,8,1,4,4,1,4,4,2,1,4,4,2,4,4,1,1,1,1,1,8,4,4,1,16,1,16,4,4,2,4,8,8,2,8,2,1,1,4,8,2,2,2,2,4,4,4,4,2])
theorem ok12 : check dd12 yy12 7 pf12 := by decide +kernel
theorem good12 : Passes dd12 yy12 7 := checkSound (by intro z h;simp only [dd12,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf12 ok12
def pf13 : Proof := (.done [1,16,2,2,2,2,2,2,2,2,2,2,4,2,16,2,16,2,2,1,1,2,2,2,2,2,1,1,1,2,2,2,2,2,2,16,2,2,2,2,2,2,16,2,2,2,1,16,8,8,8,2,8,8,8,4,4,8,4,8,4,16,16,8,1,8,1,8,8,8,8,8,1,1,1,8,8,8,8,8,16,8,8,8,8,8,8,8,16,8,8,8,4,4,4,4,4,4,4,4,4,4,2,2,2,4,4,4,4,2,2,2,2,8,2,2,4,2,4,4,4,4,16,4,2,4,4,4,4,16,16,16,4,2,4,4,4,2,4,4,4,4,8,4,1,1,16,2,2,2,2,1,1,2,1,1,16,8,8,8,8,1,1,8,1,1,16,16,4,4,1])
theorem ok13 : check dd13 yy13 7 pf13 := by decide +kernel
theorem good13 : Passes dd13 yy13 7 := checkSound (by intro z h;simp only [dd13,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf13 ok13
def pf14 : Proof := (.done [2,4,4,4,4,4,4,4,4,4,4,16,16,4,16,1,8,4,1,4,8,4,4,4,1,3,1,4,1,4,4,4,1,1,1,1,1,1,1,32,1,1,2,16,2,2,1,3,16,1,1,2,1,2,2,2,1,8,8,4,8,4,4,4,1,8,1,8,1,16,2,2,8,4,8,4,2,4,1,1,2,2,2,2,8,2,4,4,16,2,2,2,2,2,2,16,4,4,4,2,4,4,4,4,1,2,4,8,8,2,2,2,2,2,4,1,32,32,1,8,8,8,8,4,4,4,1,4,1,1,1,2,2,1,2,2,1,16,2,32,4,4,1,32,2,2,8,8,8,8,4,8,2,2,2,4,32,4,8,1,1,1,1,1,1,2,16,2,16,16,2,32,8,16,2,8,8,8,8,8,1,1,16,2,8,16,1,8,8,2,2,2,2,16,8,1,16,1,1,16,16,16,2,8,1,16])
theorem ok14 : check dd14 yy14 7 pf14 := by decide +kernel
theorem good14 : Passes dd14 yy14 7 := checkSound (by intro z h;simp only [dd14,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf14 ok14
def pf15 : Proof := (.done [16,2,2,16,8,8,4,8,8,8,8,8,8,4,4,4,8,8,2,8,8,1,8,8,8,8,2,2,8,2,2,2,4,1,1,8,2,1,1,1,8,2,2,8,2,16,16,2,2,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,1,1,2,1,2,2,2,4,1,4,4,4,2,2,2,4,1,1,4,2,4,4,4,2,8,8,4,4,4,2,8,4,4,1,16,8,8,8,4,4,2,1,16,4,4,8,2,2,2,1,1,8,2,4,4,8,2,8,8,8,4,4,4,8,4,1,4,1,8,8,8,8,1,4,1,4,4,4,4,4,8,16,16,16,16,16,1])
theorem ok15 : check dd15 yy15 7 pf15 := by decide +kernel
theorem good15 : Passes dd15 yy15 7 := checkSound (by intro z h;simp only [dd15,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf15 ok15
#print axioms good15
end Quick
