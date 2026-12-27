import SimpleT830
import SimpleT850
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle832 : Bins := [seed832,seed833,seed834,seed835,seed836,seed837,seed838,seed839,seed840,seed841,seed842,seed843,seed844,seed845,seed846,seed847,seed848,seed849,seed850,seed851,seed852,seed853,seed854,seed855,seed856,seed857,seed858,seed859,seed860,seed861,seed862,seed863]
theorem over832 : ∀ v ∈ bundle832, Fails v := by
  intro v m
  simp only [bundle832,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no832
  · exact no833
  · exact no834
  · exact no835
  · exact no836
  · exact no837
  · exact no838
  · exact no839
  · exact no840
  · exact no841
  · exact no842
  · exact no843
  · exact no844
  · exact no845
  · exact no846
  · exact no847
  · exact no848
  · exact no849
  · exact no850
  · exact no851
  · exact no852
  · exact no853
  · exact no854
  · exact no855
  · exact no856
  · exact no857
  · exact no858
  · exact no859
  · exact no860
  · exact no861
  · exact no862
  · exact no863
#print axioms over832
end Twelve
