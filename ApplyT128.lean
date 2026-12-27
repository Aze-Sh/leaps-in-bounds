import SimpleT125
import BalanceT133
import SimpleT146
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle128 : Bins := [seed128,seed129,seed130,seed131,seed132,seed133,seed134,seed135,seed136,seed137,seed138,seed139,seed140,seed141,seed142,seed143,seed144,seed145,seed146,seed147,seed148,seed149,seed150,seed151,seed152,seed153,seed154,seed155,seed156,seed157,seed158,seed159]
theorem over128 : ∀ v ∈ bundle128, Fails v := by
  intro v m
  simp only [bundle128,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no128
  · exact no129
  · exact no130
  · exact no131
  · exact no132
  · exact no133
  · exact no134
  · exact no135
  · exact no136
  · exact no137
  · exact no138
  · exact no139
  · exact no140
  · exact no141
  · exact no142
  · exact no143
  · exact no144
  · exact no145
  · exact no146
  · exact no147
  · exact no148
  · exact no149
  · exact no150
  · exact no151
  · exact no152
  · exact no153
  · exact no154
  · exact no155
  · exact no156
  · exact no157
  · exact no158
  · exact no159
#print axioms over128
end Twelve
