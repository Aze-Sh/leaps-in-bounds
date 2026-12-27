import SimpleT81
import BalanceT97
import BalanceT100
import BalanceT101
import BalanceT102
import SimpleT105
import SimpleT125
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle96 : Bins := [seed96,seed97,seed98,seed99,seed100,seed101,seed102,seed103,seed104,seed105,seed106,seed107,seed108,seed109,seed110,seed111,seed112,seed113,seed114,seed115,seed116,seed117,seed118,seed119,seed120,seed121,seed122,seed123,seed124,seed125,seed126,seed127]
theorem over96 : ∀ v ∈ bundle96, Fails v := by
  intro v m
  simp only [bundle96,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no96
  · exact no97
  · exact no98
  · exact no99
  · exact no100
  · exact no101
  · exact no102
  · exact no103
  · exact no104
  · exact no105
  · exact no106
  · exact no107
  · exact no108
  · exact no109
  · exact no110
  · exact no111
  · exact no112
  · exact no113
  · exact no114
  · exact no115
  · exact no116
  · exact no117
  · exact no118
  · exact no119
  · exact no120
  · exact no121
  · exact no122
  · exact no123
  · exact no124
  · exact no125
  · exact no126
  · exact no127
#print axioms over96
end Twelve
