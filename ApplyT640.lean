import SimpleT626
import SimpleT646
import SimpleT666
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle640 : Bins := [seed640,seed641,seed642,seed643,seed644,seed645,seed646,seed647,seed648,seed649,seed650,seed651,seed652,seed653,seed654,seed655,seed656,seed657,seed658,seed659,seed660,seed661,seed662,seed663,seed664,seed665,seed666,seed667,seed668,seed669,seed670,seed671]
theorem over640 : ∀ v ∈ bundle640, Fails v := by
  intro v m
  simp only [bundle640,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no640
  · exact no641
  · exact no642
  · exact no643
  · exact no644
  · exact no645
  · exact no646
  · exact no647
  · exact no648
  · exact no649
  · exact no650
  · exact no651
  · exact no652
  · exact no653
  · exact no654
  · exact no655
  · exact no656
  · exact no657
  · exact no658
  · exact no659
  · exact no660
  · exact no661
  · exact no662
  · exact no663
  · exact no664
  · exact no665
  · exact no666
  · exact no667
  · exact no668
  · exact no669
  · exact no670
  · exact no671
#print axioms over640
end Twelve
