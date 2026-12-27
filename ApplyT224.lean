import SimpleT206
import SimpleT226
import SimpleT246
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle224 : Bins := [seed224,seed225,seed226,seed227,seed228,seed229,seed230,seed231,seed232,seed233,seed234,seed235,seed236,seed237,seed238,seed239,seed240,seed241,seed242,seed243,seed244,seed245,seed246,seed247,seed248,seed249,seed250,seed251,seed252,seed253,seed254,seed255]
theorem over224 : ∀ v ∈ bundle224, Fails v := by
  intro v m
  simp only [bundle224,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no224
  · exact no225
  · exact no226
  · exact no227
  · exact no228
  · exact no229
  · exact no230
  · exact no231
  · exact no232
  · exact no233
  · exact no234
  · exact no235
  · exact no236
  · exact no237
  · exact no238
  · exact no239
  · exact no240
  · exact no241
  · exact no242
  · exact no243
  · exact no244
  · exact no245
  · exact no246
  · exact no247
  · exact no248
  · exact no249
  · exact no250
  · exact no251
  · exact no252
  · exact no253
  · exact no254
  · exact no255
#print axioms over224
end Twelve
