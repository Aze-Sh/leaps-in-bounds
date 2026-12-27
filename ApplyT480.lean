import SimpleT466
import SimpleT486
import SimpleT506
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle480 : Bins := [seed480,seed481,seed482,seed483,seed484,seed485,seed486,seed487,seed488,seed489,seed490,seed491,seed492,seed493,seed494,seed495,seed496,seed497,seed498,seed499,seed500,seed501,seed502,seed503,seed504,seed505,seed506,seed507,seed508,seed509,seed510,seed511]
theorem over480 : ∀ v ∈ bundle480, Fails v := by
  intro v m
  simp only [bundle480,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no480
  · exact no481
  · exact no482
  · exact no483
  · exact no484
  · exact no485
  · exact no486
  · exact no487
  · exact no488
  · exact no489
  · exact no490
  · exact no491
  · exact no492
  · exact no493
  · exact no494
  · exact no495
  · exact no496
  · exact no497
  · exact no498
  · exact no499
  · exact no500
  · exact no501
  · exact no502
  · exact no503
  · exact no504
  · exact no505
  · exact no506
  · exact no507
  · exact no508
  · exact no509
  · exact no510
  · exact no511
#print axioms over480
end Twelve
