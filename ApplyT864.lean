import SimpleT850
import SimpleT870
import SimpleT890
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle864 : Bins := [seed864,seed865,seed866,seed867,seed868,seed869,seed870,seed871,seed872,seed873,seed874,seed875,seed876,seed877,seed878,seed879,seed880,seed881,seed882,seed883,seed884,seed885,seed886,seed887,seed888,seed889,seed890,seed891,seed892,seed893,seed894,seed895]
theorem over864 : ∀ v ∈ bundle864, Fails v := by
  intro v m
  simp only [bundle864,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no864
  · exact no865
  · exact no866
  · exact no867
  · exact no868
  · exact no869
  · exact no870
  · exact no871
  · exact no872
  · exact no873
  · exact no874
  · exact no875
  · exact no876
  · exact no877
  · exact no878
  · exact no879
  · exact no880
  · exact no881
  · exact no882
  · exact no883
  · exact no884
  · exact no885
  · exact no886
  · exact no887
  · exact no888
  · exact no889
  · exact no890
  · exact no891
  · exact no892
  · exact no893
  · exact no894
  · exact no895
#print axioms over864
end Twelve
