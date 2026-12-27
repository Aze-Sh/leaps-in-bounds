import SimpleT286
import SimpleT306
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle288 : Bins := [seed288,seed289,seed290,seed291,seed292,seed293,seed294,seed295,seed296,seed297,seed298,seed299,seed300,seed301,seed302,seed303,seed304,seed305,seed306,seed307,seed308,seed309,seed310,seed311,seed312,seed313,seed314,seed315,seed316,seed317,seed318,seed319]
theorem over288 : ∀ v ∈ bundle288, Fails v := by
  intro v m
  simp only [bundle288,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no288
  · exact no289
  · exact no290
  · exact no291
  · exact no292
  · exact no293
  · exact no294
  · exact no295
  · exact no296
  · exact no297
  · exact no298
  · exact no299
  · exact no300
  · exact no301
  · exact no302
  · exact no303
  · exact no304
  · exact no305
  · exact no306
  · exact no307
  · exact no308
  · exact no309
  · exact no310
  · exact no311
  · exact no312
  · exact no313
  · exact no314
  · exact no315
  · exact no316
  · exact no317
  · exact no318
  · exact no319
#print axioms over288
end Twelve
