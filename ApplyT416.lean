import SimpleT406
import SimpleT426
import SimpleT446
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle416 : Bins := [seed416,seed417,seed418,seed419,seed420,seed421,seed422,seed423,seed424,seed425,seed426,seed427,seed428,seed429,seed430,seed431,seed432,seed433,seed434,seed435,seed436,seed437,seed438,seed439,seed440,seed441,seed442,seed443,seed444,seed445,seed446,seed447]
theorem over416 : ∀ v ∈ bundle416, Fails v := by
  intro v m
  simp only [bundle416,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no416
  · exact no417
  · exact no418
  · exact no419
  · exact no420
  · exact no421
  · exact no422
  · exact no423
  · exact no424
  · exact no425
  · exact no426
  · exact no427
  · exact no428
  · exact no429
  · exact no430
  · exact no431
  · exact no432
  · exact no433
  · exact no434
  · exact no435
  · exact no436
  · exact no437
  · exact no438
  · exact no439
  · exact no440
  · exact no441
  · exact no442
  · exact no443
  · exact no444
  · exact no445
  · exact no446
  · exact no447
#print axioms over416
end Twelve
