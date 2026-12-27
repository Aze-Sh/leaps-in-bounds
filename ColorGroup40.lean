import CheckHeavy
import ScreenGroup40
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf320 : Proof := (.done [1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,2,2,1,1,1,1,1,1,1,1,2,2,4,4,4,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,1,1,2,1,1,2,2,1,2,1,1,1,2,4,4,4,1,4,1,3,1,2,1,1,1,1,1,1,2,2,2,2,2,2,4,2,2,4,2,1,1,1,2,1,1,4,4,4,2,2,4,2,4,4,4,4,4,4,4,2,1,1,2,2,2,2,4,2])
theorem ok320 : check dd320 yy320 7 pf320 := by decide +kernel
theorem good320 : Passes dd320 yy320 7 := checkSound (by intro z h;simp only [dd320,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf320 ok320
def pf321 : Proof := (.done [8,1,1,1,1,2,1,4,1,4,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2,1,1,2,2,4,2,2,2,2,2,2,2,2,1,8,1,1,2,4,1,1,1,4,2,2,2,4,4,4,2,2,4,4,8,4,2,2,2,2,8,4,4,2,4,4,4,4,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,4,2,2,8,4,4,8,2,4,2,4,2,2,1,1,1,8,1,2,1,1,2,8,2,1,1,4,2,8,1,2,1,2,2,8,8,4,8,4,4,4,2,8,4,4,8,2,2,8,4,2,2,8,4,2,4,4,8,2,2,2,2,2,2,4,2,1,2,2,2,4,2,2,8,4,4,4,4,4,4,4,4,2,2,2,1,2,4,4,4,4,2,2,2,2,8,4,4,4,4,4,4,4,4,2,8,8,8,8,8,4,2,2,2,4,4,4,2,8,2,2,8])
theorem ok321 : check dd321 yy321 7 pf321 := by decide +kernel
theorem good321 : Passes dd321 yy321 7 := checkSound (by intro z h;simp only [dd321,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf321 ok321
def pf322 : Proof := (.done [1,1,2,4,2,4,2,4,4,1,4,2,1,2,4,4,4,4,1,4,2,2,2,2,2,2,2,2,2,2,2,2,4,4,1,2,2,1,2,2,1,1,1,1,1,1,2,1,1,1,1,2,1,2,2,2,2,2,2,2,2,2,2,1,8,1,4,4,4,2,2,2,4,4,4,1,2,8,2,2,2,2,4,4,2])
theorem ok322 : check dd322 yy322 7 pf322 := by decide +kernel
theorem good322 : Passes dd322 yy322 7 := checkSound (by intro z h;simp only [dd322,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf322 ok322
def pf323 : Proof := (.done [4,16,2,4,4,4,4,4,8,8,8,8,16,8,8,8,1,16,2,16,16,16,4,1,16,16,2,2,16,1,1,1,1,1,1,2,2,4,2,2,4,4,4,2,4,2,4,2,4,2,2,2,2,2,2,4,2,4,16,4,4,4,4,4,2,2,16,4,4,4,2,2,8,8,2,2,2,4,4,2,4,4,4,4,2,4,4,2,4,2,2,2,8,8,8,2,8,2,16,1,3,1,1,2,1,1,1,1,1,2,2,2,2,2,2,2,2,2,4,2,4,8,2,2,10,8,8,8,8,8,2,2,2,2,2,8,8,2,2,2,3,2,1,1,16,1,1,2,1,1,16,1,1,1,1,1,16,1,1,1,2,4,1,8,1,1,2,2,16,8,8,8,2,2,2,2,2,2,2,2,2,2,8,8,4,8,2,8,2,2,2,1,8,1,1,2,8,1,8,1,1,1,16,16,1,16,1,2,1,1,1,1,1,1,2,32,16,16,2,2,2,1,2,8,8,8,1,1,1,8,2,1,2,2,1,1])
theorem ok323 : check dd323 yy323 7 pf323 := by decide +kernel
theorem good323 : Passes dd323 yy323 7 := checkSound (by intro z h;simp only [dd323,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf323 ok323
def pf324 : Proof := (.done [2,2,4,4,4,4,8,2,8,1,4,4,1,1,1,8,1,1,8,2,2,2,2,2,2,2,2,1,2,4,4,2,1,1,1,1,1,1,1,4,4,2,4,4,1,4,4,4,8,4,8,8,1,1,8,8,8,1,2,4,1,4,4,4,4,8,4,4,4,8,8,8,4,4,4,4,4,4,1,8,1,2,2,4,4,2,8,16,4,4,8,4,16,2,1,4,8,1])
theorem ok324 : check dd324 yy324 7 pf324 := by decide +kernel
theorem good324 : Passes dd324 yy324 7 := checkSound (by intro z h;simp only [dd324,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf324 ok324
def pf325 : Proof := (.done [2,4,2,1,1,1,1,2,4,4,1,1,4,8,1,1,1,4,2,2,4,4,8,2,2,1,4,2,2,4,8,2,2,4,4,8,1,8,8,8,4,2,1,2,1,8,2,8,4,1,1,1,1,4,2,2,1,1,1,1,2,1,1,2,1,4,8,1,1,1,1,2,2,1,2])
theorem ok325 : check dd325 yy325 7 pf325 := by decide +kernel
theorem good325 : Passes dd325 yy325 7 := checkSound (by intro z h;simp only [dd325,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf325 ok325
def pf326 : Proof := (.done [1,1,4,1,2,4,4,2,2,2,4,4,1,4,2,2,2,4,4,2,2,2,2,2,1,2,2,2,2,1,1,1,2,1,1,1,1,2,4,1,1,2,1,1,1,2,1,4,2,2,1,1,2,4,4,4,1])
theorem ok326 : check dd326 yy326 7 pf326 := by decide +kernel
theorem good326 : Passes dd326 yy326 7 := checkSound (by intro z h;simp only [dd326,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf326 ok326
def pf327 : Proof := (.done [32,1,1,1,8,1,1,16,2,2,2,16,2,16,4,4,12,4,4,4,4,4,4,4,16,4,4,4,4,4,4,2,32,4,1,3,1,1,1,1,3,1,1,1,1,1,3,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,16,1,1,16,1,2,2,2,1,1,1,1,1,1,1,2,3,1,1,2,1,1,1,1,1,16,16,16,16,2,1,16,1,1,1,1,4,20,4,4,4,4,1,16,1,16,4,1,16,1,1,1,3,1,4,1,1,4,1,1,4,20,4,4,4,1,1,4,4,1,4,1,4,4,16,16,16,4,4,1,4,1,4,1,32,32,1,1,1,1,1,1,1,3,7,3,1,3,1,2,3,1,1,1,3,1,1,1,2,3,1,4,1,1,1,1,1,1,3,1,1,1,1,1,1,2,1,3,1,1,1,1,2,1,2,1,3,1,1,2,1,1,2,2,2,16,8,2,1,1,1,1,1,2,3,2,2,3,1,1,1,1,8,9,1,8,1,1,2,2,2,2,1,2,2,1,1,2,3,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,4,4,5,1,4,4,1,1,1,1,1,1,4,4,8,2,2,1,1,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,32,1,1,16,1,4,1,4,1,2,1,1,2,2,1,3,1,1,1,1,2,1,1,2,2,2,2,32,1,4,16,8,32,4,4,4,4,4,1,2,2,8,2,2,2,4,2,8,4,8,4,8,8,1,1,1,1,1,1,1,1,1,2,1,1,4,16,16,8,4,4,1,1,1,2,1,1,4,2,2,10,2,2,2,2,2,2,2,2,2,8,2,2,8,2,2,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,2,2,8,2,8,32,8,2,1,2,2,8,1,8,8,10,8,2,2,2,8,8,8,8,2,2,4,2,2,4,8,8,8,4,8,1,2,1,1,2,1,16,4,2,32,32,4,16,16,1,1,1,4,1,1,16,4,4,4,4,16,2,2,4,4,1,1,1,1,1,1,1,2,16,16,16,8,16,16,16,16,16,1,2,1,1,1,2,8,16,4,1,4,4,4,4,32,2,3,1,1,1,1,1,1,2,32,2,1,1,2,2,8,4,8,8,4,1,4,2,32,16,16,16,8,8,2,2,1,8,8,8,2,2,2])
theorem ok327 : check dd327 yy327 7 pf327 := by decide +kernel
theorem good327 : Passes dd327 yy327 7 := checkSound (by intro z h;simp only [dd327,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf327 ok327
#print axioms good327
end Quick
