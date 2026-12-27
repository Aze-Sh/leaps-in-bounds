import WideOutreach
import TargetLists
import Elite48
import Elite49
import Elite50
import Elite51
import Elite52
import Elite53
namespace Narrow
open Mark F5
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
def co192 : Bins := [k11v192,k11v193,k11v194,k11v195]
theorem done192 : ∀ v ∈ co192, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co192,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit192
  · exact limit193
  · exact limit194
  · exact limit195
def co196 : Bins := [k11v196,k11v197,k11v198,k11v199]
theorem done196 : ∀ v ∈ co196, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co196,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit196
  · exact limit197
  · exact limit198
  · exact limit199
def co200 : Bins := [k11v200,k11v201,k11v202,k11v203]
theorem done200 : ∀ v ∈ co200, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co200,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit200
  · exact limit201
  · exact limit202
  · exact limit203
def co204 : Bins := [k11v204,k11v205,k11v206,k11v207]
theorem done204 : ∀ v ∈ co204, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co204,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit204
  · exact limit205
  · exact limit206
  · exact limit207
def co208 : Bins := [k11v208,k11v209,k11v210,k11v211]
theorem done208 : ∀ v ∈ co208, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co208,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit208
  · exact limit209
  · exact limit210
  · exact limit211
def co212 : Bins := [k11v212,k11v213]
theorem done212 : ∀ v ∈ co212, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co212,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact limit212
  · exact limit213
#print axioms done212
end Narrow
