import SimpleT950
import SimpleT970
import SimpleT990
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle960 : Bins := [seed960,seed961,seed962,seed963,seed964,seed965,seed966,seed967,seed968,seed969,seed970,seed971,seed972,seed973,seed974,seed975,seed976,seed977,seed978,seed979,seed980,seed981,seed982,seed983,seed984,seed985,seed986,seed987,seed988,seed989,seed990,seed991]
theorem over960 : ∀ v ∈ bundle960, Fails v := by
  intro v m
  simp only [bundle960,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no960
  · exact no961
  · exact no962
  · exact no963
  · exact no964
  · exact no965
  · exact no966
  · exact no967
  · exact no968
  · exact no969
  · exact no970
  · exact no971
  · exact no972
  · exact no973
  · exact no974
  · exact no975
  · exact no976
  · exact no977
  · exact no978
  · exact no979
  · exact no980
  · exact no981
  · exact no982
  · exact no983
  · exact no984
  · exact no985
  · exact no986
  · exact no987
  · exact no988
  · exact no989
  · exact no990
  · exact no991
#print axioms over960
end Twelve
