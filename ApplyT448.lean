import SimpleT446
import SimpleT466
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle448 : Bins := [seed448,seed449,seed450,seed451,seed452,seed453,seed454,seed455,seed456,seed457,seed458,seed459,seed460,seed461,seed462,seed463,seed464,seed465,seed466,seed467,seed468,seed469,seed470,seed471,seed472,seed473,seed474,seed475,seed476,seed477,seed478,seed479]
theorem over448 : ∀ v ∈ bundle448, Fails v := by
  intro v m
  simp only [bundle448,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no448
  · exact no449
  · exact no450
  · exact no451
  · exact no452
  · exact no453
  · exact no454
  · exact no455
  · exact no456
  · exact no457
  · exact no458
  · exact no459
  · exact no460
  · exact no461
  · exact no462
  · exact no463
  · exact no464
  · exact no465
  · exact no466
  · exact no467
  · exact no468
  · exact no469
  · exact no470
  · exact no471
  · exact no472
  · exact no473
  · exact no474
  · exact no475
  · exact no476
  · exact no477
  · exact no478
  · exact no479
#print axioms over448
end Twelve
