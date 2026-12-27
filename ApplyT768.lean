import SimpleT749
import SimpleT770
import SimpleT790
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle768 : Bins := [seed768,seed769,seed770,seed771,seed772,seed773,seed774,seed775,seed776,seed777,seed778,seed779,seed780,seed781,seed782,seed783,seed784,seed785,seed786,seed787,seed788,seed789,seed790,seed791,seed792,seed793,seed794,seed795,seed796,seed797,seed798,seed799]
theorem over768 : ∀ v ∈ bundle768, Fails v := by
  intro v m
  simp only [bundle768,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no768
  · exact no769
  · exact no770
  · exact no771
  · exact no772
  · exact no773
  · exact no774
  · exact no775
  · exact no776
  · exact no777
  · exact no778
  · exact no779
  · exact no780
  · exact no781
  · exact no782
  · exact no783
  · exact no784
  · exact no785
  · exact no786
  · exact no787
  · exact no788
  · exact no789
  · exact no790
  · exact no791
  · exact no792
  · exact no793
  · exact no794
  · exact no795
  · exact no796
  · exact no797
  · exact no798
  · exact no799
#print axioms over768
end Twelve
