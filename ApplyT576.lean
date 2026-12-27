import SimpleT566
import SimpleT586
import SimpleT606
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle576 : Bins := [seed576,seed577,seed578,seed579,seed580,seed581,seed582,seed583,seed584,seed585,seed586,seed587,seed588,seed589,seed590,seed591,seed592,seed593,seed594,seed595,seed596,seed597,seed598,seed599,seed600,seed601,seed602,seed603,seed604,seed605,seed606,seed607]
theorem over576 : ∀ v ∈ bundle576, Fails v := by
  intro v m
  simp only [bundle576,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no576
  · exact no577
  · exact no578
  · exact no579
  · exact no580
  · exact no581
  · exact no582
  · exact no583
  · exact no584
  · exact no585
  · exact no586
  · exact no587
  · exact no588
  · exact no589
  · exact no590
  · exact no591
  · exact no592
  · exact no593
  · exact no594
  · exact no595
  · exact no596
  · exact no597
  · exact no598
  · exact no599
  · exact no600
  · exact no601
  · exact no602
  · exact no603
  · exact no604
  · exact no605
  · exact no606
  · exact no607
#print axioms over576
end Twelve
