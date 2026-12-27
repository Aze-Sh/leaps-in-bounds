import CheckHeavy
import ScreenGroup27
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf216 : Proof := (.done [1,2,1,3,1,1,1,1,1,1,1,1,1,1,1,4,2,4,2,8,1,1,2,1,1,1,1,1,1,2,2,2,2,2,4,1,2,2,1,2,2,1,4,2,2,1,4,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,1,4,1,4,1,4,4,4,4,4,4,4,1,4,4,1,2,2,2,2,2,2,2,2,2,1,1,4,2,2,2,2,4,4,4,4,1])
theorem ok216 : check dd216 yy216 7 pf216 := by decide +kernel
theorem good216 : Passes dd216 yy216 7 := checkSound (by intro z h;simp only [dd216,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf216 ok216
def pf217 : Proof := (.done [1,1,8,2,4,2,4,2,8,4,2,2,8,8,8,4,2,8,2,4,2,4,4,1,4,4,1,2,4,4,2,2,2,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,4,1,8,2,4,2,2,2,1,8,8,4,2,4,2,8,2,4,4,1,1,1,1,8,2,2])
theorem ok217 : check dd217 yy217 7 pf217 := by decide +kernel
theorem good217 : Passes dd217 yy217 7 := checkSound (by intro z h;simp only [dd217,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf217 ok217
def pf218 : Proof := (.done [1,2,2,8,2,2,1,1,16,2,2,2,2,2,4,1,2,16,2,4,4,4,2,4,2,2,1,4,2,2,4,4,4,2,2,4,4,1,1,4,4,1,1,1,8,8,8,8,4,4,2,8,2,8,8,8,8,1,1,4,4,4,4,8,8,1,1,1,1,1,1,1,3,1,1,2,1,1,3,1,1,2,1,1,1,1,2,2,10,2,2,1,2,1,2,1,2,1,1,3,1,1,1,1,1,2,1,1,2,2,2,2,16,2,10,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,3,1,16,8,1,1,8,8,4,2,1,1,2,1,2,2,1,2,1,2,1,2,1,1,1,1,1,1,2,16,2,2,2,2,2,1,1,1,1,16,2,1,3,1,1,1,8,16,2,2,16,2,2,2,1,2,1,2,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,1,16,1,1,1,16,1,1,16,1,8,1,1,1,1,1,1,2,2,1,1,1,1,1,8,2,2,1,2,8,1,1,1,2,1,1,1])
theorem ok218 : check dd218 yy218 7 pf218 := by decide +kernel
theorem good218 : Passes dd218 yy218 7 := checkSound (by intro z h;simp only [dd218,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf218 ok218
def pf219 : Proof := (.done [1,3,1,1,1,1,1,1,1,1,2,2,2,8,2,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,4,8,1,1,1,1,1,1,4,8,8,8,8,1,4,1,1,1,1,1,2,1,1,1,2,2,2,2,2,1,1,1,1,2,8,2,1,1,1,1,1,1,1,2,4,2,2,4,4,4,4,4,4,4,4,4,4,4,4,2,2,4,4,4,4,1,1,1,4,4,2,1,2,2,2,2,2,2,1,2,4,1,1,4,4,4,1,2,2,2,2,1,1,1,1,8,4,1,1,1,1,1,1,1,4,1,1,4,4,1,4,2,2,2,2,2])
theorem ok219 : check dd219 yy219 7 pf219 := by decide +kernel
theorem good219 : Passes dd219 yy219 7 := checkSound (by intro z h;simp only [dd219,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf219 ok219
def pf220 : Proof := (.done [2,1,2,1,1,1,2,2,2,1,2,2,1,2,2,2,2,1,2,1,2,2,4,2,2,2,4,2,2,2,2,2,2,2,2,2,2,2,4,2,2,1,2,4,2,2,2,1,8,1,4,4,4,4,4,8,1,8,2,1,1,1,2,2,2,2,1,2,2,4,1,1,1,1,1,1,4,8,1,4,1,4,4,4,4,4,4,4,4,4,1,1,2,4,1,1])
theorem ok220 : check dd220 yy220 7 pf220 := by decide +kernel
theorem good220 : Passes dd220 yy220 7 := checkSound (by intro z h;simp only [dd220,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf220 ok220
def pf221 : Proof := (.done [2,2,2,1,2,4,1,1,2,4,2,4,1,1,2,4,1,4,2,1,1,4,1,1,4,1,4,1,4,1,1,1,4,2,1,1,1,1,2,2,2,2,1,1,2,1,1,8,1,1,2,2,1,2,1,1,2,2,2,2,2,2,2,1,2,4,2,1,4,1,2,1,1,1,2,1,2,2])
theorem ok221 : check dd221 yy221 7 pf221 := by decide +kernel
theorem good221 : Passes dd221 yy221 7 := checkSound (by intro z h;simp only [dd221,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf221 ok221
def pf222 : Proof := (.done [2,1,2,4,2,1,2,4,2,2,1,4,2,2,1,2,1,1,1,1,2,2,4,2,2,4,2,4,2,2,2,1,1,1])
theorem ok222 : check dd222 yy222 7 pf222 := by decide +kernel
theorem good222 : Passes dd222 yy222 7 := checkSound (by intro z h;simp only [dd222,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf222 ok222
def pf223 : Proof := (.done [4,1,2,1,2,1,1,2,2,2,4,4,4,2,1,2,1,2,2,1,1,1,2,2,2,2,2,2,2,1,4,1,2,2,2,2,2,4,1,2,2,2,2,4,2,2,1,1,2,1,1,4,1,1,2,2,2,2,1,1,4,1,1,1,1,1,1,1,1,4,1,2,2,4,4,4,1,4,2,4,1,1,1,2,2,2,2,1,1,1,1,2,2,1,1,1,4,1,4,4,2,2,2,1,1,8,8,8,2,8,4,1,1,2,4,1,1,4,4,4])
theorem ok223 : check dd223 yy223 7 pf223 := by decide +kernel
theorem good223 : Passes dd223 yy223 7 := checkSound (by intro z h;simp only [dd223,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf223 ok223
#print axioms good223
end Quick
