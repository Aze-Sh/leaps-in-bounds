import CheckHeavy
import ScreenGroup91
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf728 : Proof := (.done [2,2,2,2,2,6,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,2,1,2,2,2,2,2,1,3,2,2,1,2,1,1,1,1,2,2,2,2,1,1,1,1,2,4,2,1,1,1,1,2,1,1,1,2,2,1,1,1,2,1,4,2,4,4,4,4,4,4,4,1,4,1,4,2,1,4,1,2,2,2])
theorem ok728 : check dd728 yy728 7 pf728 := by decide +kernel
theorem good728 : Passes dd728 yy728 7 := checkSound (by intro z h;simp only [dd728,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf728 ok728
def pf729 : Proof := (.done [2,1,1,2,1,1,1,1,1,2,2,4,2,2,4,2,2,4,4,1,1,4,2,2,1,1,1,2,8,1,1,2,1,1,4,1,1,4,1,8,4,4,4,4,4,4,4,4,2,2,4,4,4,1,4,4,4,4,2,1,2,1,1,1,1,1,1,1,2,1,1,1,1,2,1,8,1,4,4,4,1,1])
theorem ok729 : check dd729 yy729 7 pf729 := by decide +kernel
theorem good729 : Passes dd729 yy729 7 := checkSound (by intro z h;simp only [dd729,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf729 ok729
def pf730 : Proof := (.done [4,4,2,4,4,4,2,4,2,4,4,1,2,2,1,4,2,2,1,2,2,6,2,2,2,2,2,2,2,2,2,4,4,2,2,2,2,2,2,2,1,1,1,2,2,4,1,4,4,4,4,4,12,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,2,4,2,2,2,4,4,1,2,1,4,4,2,4,1,1,8,4,12,4,4,4,4,4,4,4,4,4,2,2,1,1,4,4,4,1,4,4,8,2,2,2,8,16,16,16,16,8,16,8,2,16,4,2,4,8,16,2,1,2,1,16,2,2,8,4,4,4,8,4,2,2,2,4,1,2,1,1,3,1,1,1,1,1,1,1,2,1,2,4,4,4,12,4,12,4,4,4,4,4,4,12,4,4,4,4,4,6,2,2,2,2,4,4,2,2,4,4,4,4,4,8,8,16,8,8,8,8,4,4,4,4,2,2,1,8,4,4,8,2,2,4,1,1,1,1,2,1,1,2,1,1,2,2,2,1,1,1,8,8,8,8,8,4,4,4,4,4,4,4,12,4,4,4,4,4,4,4,4,4,1,8,2,4,12,4,2,4,4,4,4,4,2,4,4,2,4,2,4,4,4,4,8,8,8,8,4,4,4,4,4,2,4,8,16,1,1,1,2,8,8,8,4,4,8,4])
theorem ok730 : check dd730 yy730 7 pf730 := by decide +kernel
theorem good730 : Passes dd730 yy730 7 := checkSound (by intro z h;simp only [dd730,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf730 ok730
def pf731 : Proof := (.done [2,2,2,2,2,4,2,8,4,8,8,2,4,1,4,2,1,4,4,8,1,3,1,1,1,8,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,2,8,1,2,2,4,2,4,3,2,2,2,1,4,4,4,8,4,4,4,4,4,1,4,4,4,2,1,1,2,2,8,2,2,2,1,1,1,1,1,1,1,4,1,1,2,1,1,1,1,1,2,1,1,4,1,4,1,8,8,8,4,8,1,1,1,1,1,1])
theorem ok731 : check dd731 yy731 7 pf731 := by decide +kernel
theorem good731 : Passes dd731 yy731 7 := checkSound (by intro z h;simp only [dd731,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf731 ok731
def pf732 : Proof := (.done [4,4,4,4,4,4,4,2,2,2,4,4,1,4,4,4,4,4,8,1,8,2,2,2,8,8,4,4,2,2,2,2,1,4,4,1,1,1,1,4,1,1,2,8,1,2,2,1,2,1,2,1,8,1,1,1,8,2,2,2,2,8,1,8,2,2,2,2,2,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1])
theorem ok732 : check dd732 yy732 7 pf732 := by decide +kernel
theorem good732 : Passes dd732 yy732 7 := checkSound (by intro z h;simp only [dd732,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf732 ok732
def pf733 : Proof := (.done [2,2,1,1,4,8,4,4,4,4,4,8,4,4,2,8,8,2,2,1,1,1,1,1,2,1,1,1,4,1,3,1,1,2,1,2,1,1,1,1,2,1,2,2,2,1,1,1,1,1,2,1,1,1,8,4,8,4,2,8,2,4,8,2,1,2,4,2,8,8,2,2,2,4,8,2,2,2,4,2,2,1,3,2,1,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,1,1,1,4,2,4,1,1,1,4,4,4,4,1,1,1,4,1,1,2,1,2,2,2,2,2,2,2,1,4,1,8,1,2,1,2])
theorem ok733 : check dd733 yy733 7 pf733 := by decide +kernel
theorem good733 : Passes dd733 yy733 7 := checkSound (by intro z h;simp only [dd733,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf733 ok733
def pf734 : Proof := (.done [4,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,2,4,2,4,8,2,2,2,4,2,4,2,1,8,8,8,8,2,4,4,1,2,8,8,4,8,1,8,4,2,2,4,2,2,4,2,2,2,2,4,1,2,1,1,2,2,2,2,2,2,2,1])
theorem ok734 : check dd734 yy734 7 pf734 := by decide +kernel
theorem good734 : Passes dd734 yy734 7 := checkSound (by intro z h;simp only [dd734,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf734 ok734
def pf735 : Proof := (.done [2,1,2,2,1,1,2,2,2,1,1,1,1,1,2,1,1,2,3,1,2,2,1,2,1,1,1,2,1,2,1,1,2,1,1,2,2,1,2,1,1,1,4,1,1,2,2,3,1,1,1,1,2,2,2,1,1,1,1,2,2,2,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1])
theorem ok735 : check dd735 yy735 7 pf735 := by decide +kernel
theorem good735 : Passes dd735 yy735 7 := checkSound (by intro z h;simp only [dd735,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf735 ok735
#print axioms good735
end Quick
