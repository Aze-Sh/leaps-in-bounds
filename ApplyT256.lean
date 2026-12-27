import SimpleT246
import SimpleT266
import SimpleT286
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle256 : Bins := [seed256,seed257,seed258,seed259,seed260,seed261,seed262,seed263,seed264,seed265,seed266,seed267,seed268,seed269,seed270,seed271,seed272,seed273,seed274,seed275,seed276,seed277,seed278,seed279,seed280,seed281,seed282,seed283,seed284,seed285,seed286,seed287]
theorem over256 : ∀ v ∈ bundle256, Fails v := by
  intro v m
  simp only [bundle256,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no256
  · exact no257
  · exact no258
  · exact no259
  · exact no260
  · exact no261
  · exact no262
  · exact no263
  · exact no264
  · exact no265
  · exact no266
  · exact no267
  · exact no268
  · exact no269
  · exact no270
  · exact no271
  · exact no272
  · exact no273
  · exact no274
  · exact no275
  · exact no276
  · exact no277
  · exact no278
  · exact no279
  · exact no280
  · exact no281
  · exact no282
  · exact no283
  · exact no284
  · exact no285
  · exact no286
  · exact no287
#print axioms over256
end Twelve
