import CheckHeavy
import ScreenGroup18
namespace Quick
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def pf144 : Proof := (.done [1,1,1,1,1,2,16,1,2,1,1,1,1,1,1,1,1,2,2,2,2,4,1,1,1,2,1,2,16,1,2,8,8,8,8,8,16,1,4,8,1,1,8,2,8,8,8,2,1,1,1,2,2,1,3,2,1,1,8,1,3,16,2,1,16,1,1,1,8,1,1,2,8,6,2,2,2,1,1,2,2,1,1,1,3,1,1,1,1,2,1,1,1,1,2,8,5,1,1,4,8,4,1,1,1,1,4,1,1,2,2,2,2,2,2,2,1,1,2,2,2,1,1,8,9,8,1,8,1,2,8,1,1,1,16,8,8,1,1,8,2,32,1,4,1,1,2,16,1,1,1,1,4,4,4,4,1,1,16,1,2,2,2,2,1,2,4,4,2,2,2,1,1,4,8,2,1,1,2,2,2,2,2,2,4,8,8,8,8,1,1,8,8,16,4,4,4,4,8,1,1,16,8,4,1,9,1,1,1,8,1,8,1,8,8,8,1,1,1,8,8,1,1,16,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,1,8,1,1,1,2,2,16,2,2,2,1,1,2,2,1,4,4,1,1,1,2,4,2,2,4,4,2,1,1,2,8,1,1,1,1,1,16,1,2,8,8,2,16,1,2,8,1,1,2,2,1,4,1,1,1,2,2,2,2,2,2,2,2,4,2,2,8,1,2,1,2,8,8,2,2,2,8,8,1,5,1,16,8,1,1,4,1,8,8,8,8,8,1,1,1,2,2,16,1,8,1,2,1,1,4,1,4,4,1,8])
theorem ok144 : check dd144 yy144 7 pf144 := by decide +kernel
theorem good144 : Passes dd144 yy144 7 := checkSound (by intro z h;simp only [dd144,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf144 ok144
def pf145 : Proof := (.done [4,4,1,4,4,8,8,4,4,1,2,6,2,8,2,2,2,2,8,8,8,2,2,2,2,2,8,2,1,1,1,2,2,2,1,1,8,1,2,6,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8,8,8,2,2,1,2,1,1,2,2,1,1,2,8,1,1,2,2,4,2,4,2,1,2,2,8,1,3,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,2,4,2,2,4,1,4,4,4,4,8,4,4,4,1,4,1,1,4,4,4,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,4,8,8,8,2,4,4,1,1,1,1,1,1,1,1,1,1,8,2,8,4,5,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,8,1,1,4,2,2,2,2,1,1,1,1,2,8,1,1,1])
theorem ok145 : check dd145 yy145 7 pf145 := by decide +kernel
theorem good145 : Passes dd145 yy145 7 := checkSound (by intro z h;simp only [dd145,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf145 ok145
def pf146 : Proof := (.done [1,1,16,4,16,8,2,2,2,2,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,8,8,2,2,16,4,2,2,2,2,2,4,1,4,4,1,1,4,8,4,8,1,8,1,16,1,8,4,8,1,2,2,2,4,2,16,4,4,4,16,8,4,4,8,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,4,1,2,2,1,1,2,1,1,2,2,1,8,1,2,2,1,1,1,8,2,2,1,2,2,4,4,4,4,1,4,1,1,8,4,4,4,1,1,1,1,4,8,2,2,8,4,4])
theorem ok146 : check dd146 yy146 7 pf146 := by decide +kernel
theorem good146 : Passes dd146 yy146 7 := checkSound (by intro z h;simp only [dd146,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf146 ok146
def pf147 : Proof := (.done [1,1,2,2,2,1,1,2,1,2,2,1,2,1,1,4,4,8,1,8,1,2,1,1,1,1,1,1,1,4,1,3,1,1,8,1,1,1,1,1,1,1,1,1,8,8,8,4,8,1,1,2,4,1,1,1,2,2,2,2,4,1,1,1,1,1,1,1,1,2,2,2,2,4,1,4,1,2,4,2,1,2,2,1,2,4,2,1,2,1,1,1,1,2,2,1,8,2,2,8,2,8,1,1,2,4,4,4,4,1,1,1,4,4,4,1,1,8,8,8,8,8,4,2,2,2,2,4,2,2])
theorem ok147 : check dd147 yy147 7 pf147 := by decide +kernel
theorem good147 : Passes dd147 yy147 7 := checkSound (by intro z h;simp only [dd147,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf147 ok147
def pf148 : Proof := (.done [8,8,1,1,1,1,1,1,1,1,1,1,1,4,2,2,1,2,8,8,8,2,16,1,1,1,1,1,1,1,2,4,1,1,4,2,4,2,2,8,1,1,1,4,2,2,2,1,1,2,16,4,4,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,4,1,1,2,1,2,1,2,2,8,8,8,1,2,2,2,8,8,2,2,16,2,2,2,1])
theorem ok148 : check dd148 yy148 7 pf148 := by decide +kernel
theorem good148 : Passes dd148 yy148 7 := checkSound (by intro z h;simp only [dd148,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf148 ok148
def pf149 : Proof := (.done [4,16,16,16,8,16,8,4,1,4,4,1,8,8,2,4,8,8,4,8,8,8,4,4,8,8,8,8,8,8,8,8,8,4,4,1,8,16,2,4,2,16,2,2,3,1,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,16,16,16,16,2,1,4,1,1,1,2,4,8,8,4,2,16,2,2,2,2,2,2,10,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2])
theorem ok149 : check dd149 yy149 7 pf149 := by decide +kernel
theorem good149 : Passes dd149 yy149 7 := checkSound (by intro z h;simp only [dd149,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf149 ok149
def pf150 : Proof := (.done [2,2,16,2,2,8,1,1,8,1,3,2,1,1,2,8,2,16,1,8,8,8,2,8,2,8,1,1,1,1,1,8,1,1,8,2,2,2,2,2,2,1,1,4,1,2,8,16,2,1,1,1,8,1,2,2,1,1,1,1,1,1,16,4,4,2,2,8,2,2,1,1,1,1,16,8,8,8,8,8,16,8,8,1,2,2,2,2,16,8,4,8,4,16,4,8,1,4,2,4,2,2,1,4,4,8,4])
theorem ok150 : check dd150 yy150 7 pf150 := by decide +kernel
theorem good150 : Passes dd150 yy150 7 := checkSound (by intro z h;simp only [dd150,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf150 ok150
def pf151 : Proof := (.done [1,1,2,2,2,2,1,8,8,1,1,1,4,4,1,2,2,4,1,1,1,4,1,1,1,2,2,2,8,4,2,4,2,8,2,1,1,4,2,2,2,2,2,2,8,1,8,4,1,2,2,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,1,1,4,1,1,2,2,2,2,2,2,2,2,2,2,2,2,1,4,1,1,1,4,8,8,1,1,2,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,8,2,2,2,2,2,2,4,4,2,4,2,4,4,4,4,2,2,2,4,4,2,2,8,8,8,1,8,8,1,3,8,1,1,8,2,8,1,2,1,8,8,8,8,8,8,8,4,4,4,1,8,2,1,1,2,8,4,1,4,4,4,8,8,8,2,8,1,2,2,4,1,2,2,2,8,8,8,1,8,1,2,2,2])
theorem ok151 : check dd151 yy151 7 pf151 := by decide +kernel
theorem good151 : Passes dd151 yy151 7 := checkSound (by intro z h;simp only [dd151,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) pf151 ok151
#print axioms good151
end Quick
