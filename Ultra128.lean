import WideOutreach
import TargetLists
import Elite32
import Elite33
import Elite34
import Elite35
import Elite36
import Elite37
import Elite38
import Elite39
namespace Narrow
open Mark F5
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
def co128 : Bins := [k11v128,k11v129,k11v130,k11v131]
theorem done128 : ∀ v ∈ co128, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co128,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit128
  · exact limit129
  · exact limit130
  · exact limit131
def co132 : Bins := [k11v132,k11v133,k11v134,k11v135]
theorem done132 : ∀ v ∈ co132, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co132,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit132
  · exact limit133
  · exact limit134
  · exact limit135
def co136 : Bins := [k11v136,k11v137,k11v138,k11v139]
theorem done136 : ∀ v ∈ co136, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co136,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit136
  · exact limit137
  · exact limit138
  · exact limit139
def co140 : Bins := [k11v140,k11v141,k11v142,k11v143]
theorem done140 : ∀ v ∈ co140, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co140,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit140
  · exact limit141
  · exact limit142
  · exact limit143
def co144 : Bins := [k11v144,k11v145,k11v146,k11v147]
theorem done144 : ∀ v ∈ co144, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit144
  · exact limit145
  · exact limit146
  · exact limit147
def co148 : Bins := [k11v148,k11v149,k11v150,k11v151]
theorem done148 : ∀ v ∈ co148, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co148,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit148
  · exact limit149
  · exact limit150
  · exact limit151
def co152 : Bins := [k11v152,k11v153,k11v154,k11v155]
theorem done152 : ∀ v ∈ co152, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co152,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit152
  · exact limit153
  · exact limit154
  · exact limit155
def co156 : Bins := [k11v156,k11v157,k11v158,k11v159]
theorem done156 : ∀ v ∈ co156, Wider.Avoid 11 7 v := by
  intro v m
  simp only [co156,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact limit156
  · exact limit157
  · exact limit158
  · exact limit159
#print axioms done156
end Narrow
