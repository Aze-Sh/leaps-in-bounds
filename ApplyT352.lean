import SimpleT346
import SimpleT366
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle352 : Bins := [seed352,seed353,seed354,seed355,seed356,seed357,seed358,seed359,seed360,seed361,seed362,seed363,seed364,seed365,seed366,seed367,seed368,seed369,seed370,seed371,seed372,seed373,seed374,seed375,seed376,seed377,seed378,seed379,seed380,seed381,seed382,seed383]
theorem over352 : ∀ v ∈ bundle352, Fails v := by
  intro v m
  simp only [bundle352,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no352
  · exact no353
  · exact no354
  · exact no355
  · exact no356
  · exact no357
  · exact no358
  · exact no359
  · exact no360
  · exact no361
  · exact no362
  · exact no363
  · exact no364
  · exact no365
  · exact no366
  · exact no367
  · exact no368
  · exact no369
  · exact no370
  · exact no371
  · exact no372
  · exact no373
  · exact no374
  · exact no375
  · exact no376
  · exact no377
  · exact no378
  · exact no379
  · exact no380
  · exact no381
  · exact no382
  · exact no383
#print axioms over352
end Twelve
