import SimpleT186
import SimpleT206
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle192 : Bins := [seed192,seed193,seed194,seed195,seed196,seed197,seed198,seed199,seed200,seed201,seed202,seed203,seed204,seed205,seed206,seed207,seed208,seed209,seed210,seed211,seed212,seed213,seed214,seed215,seed216,seed217,seed218,seed219,seed220,seed221,seed222,seed223]
theorem over192 : ∀ v ∈ bundle192, Fails v := by
  intro v m
  simp only [bundle192,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no192
  · exact no193
  · exact no194
  · exact no195
  · exact no196
  · exact no197
  · exact no198
  · exact no199
  · exact no200
  · exact no201
  · exact no202
  · exact no203
  · exact no204
  · exact no205
  · exact no206
  · exact no207
  · exact no208
  · exact no209
  · exact no210
  · exact no211
  · exact no212
  · exact no213
  · exact no214
  · exact no215
  · exact no216
  · exact no217
  · exact no218
  · exact no219
  · exact no220
  · exact no221
  · exact no222
  · exact no223
#print axioms over192
end Twelve
