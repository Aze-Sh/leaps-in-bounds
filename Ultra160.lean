import WideOutreach
import TargetLists
import Elite40
import Elite41
import Elite42
import Elite43
import Elite44
import Elite45
import Elite46
import Elite47
namespace Narrow
open Mark F5
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
def co160 : Bins := [k11v160,k11v161,k11v162,k11v163]
theorem done160 : ∀ v ∈ co160, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co160,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit160
  · exact limit161
  · exact limit162
  · exact limit163
def co164 : Bins := [k11v164,k11v165,k11v166,k11v167]
theorem done164 : ∀ v ∈ co164, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co164,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit164
  · exact limit165
  · exact limit166
  · exact limit167
def co168 : Bins := [k11v168,k11v169,k11v170,k11v171]
theorem done168 : ∀ v ∈ co168, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co168,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit168
  · exact limit169
  · exact limit170
  · exact limit171
def co172 : Bins := [k11v172,k11v173,k11v174,k11v175]
theorem done172 : ∀ v ∈ co172, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co172,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit172
  · exact limit173
  · exact limit174
  · exact limit175
def co176 : Bins := [k11v176,k11v177,k11v178,k11v179]
theorem done176 : ∀ v ∈ co176, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co176,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit176
  · exact limit177
  · exact limit178
  · exact limit179
def co180 : Bins := [k11v180,k11v181,k11v182,k11v183]
theorem done180 : ∀ v ∈ co180, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co180,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit180
  · exact limit181
  · exact limit182
  · exact limit183
def co184 : Bins := [k11v184,k11v185,k11v186,k11v187]
theorem done184 : ∀ v ∈ co184, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co184,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit184
  · exact limit185
  · exact limit186
  · exact limit187
def co188 : Bins := [k11v188,k11v189,k11v190,k11v191]
theorem done188 : ∀ v ∈ co188, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co188,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit188
  · exact limit189
  · exact limit190
  · exact limit191
#print axioms done188
end Narrow
