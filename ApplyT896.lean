import SimpleT890
import SimpleT910
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle896 : Bins := [seed896,seed897,seed898,seed899,seed900,seed901,seed902,seed903,seed904,seed905,seed906,seed907,seed908,seed909,seed910,seed911,seed912,seed913,seed914,seed915,seed916,seed917,seed918,seed919,seed920,seed921,seed922,seed923,seed924,seed925,seed926,seed927]
theorem over896 : ∀ v ∈ bundle896, Fails v := by
  intro v m
  simp only [bundle896,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no896
  · exact no897
  · exact no898
  · exact no899
  · exact no900
  · exact no901
  · exact no902
  · exact no903
  · exact no904
  · exact no905
  · exact no906
  · exact no907
  · exact no908
  · exact no909
  · exact no910
  · exact no911
  · exact no912
  · exact no913
  · exact no914
  · exact no915
  · exact no916
  · exact no917
  · exact no918
  · exact no919
  · exact no920
  · exact no921
  · exact no922
  · exact no923
  · exact no924
  · exact no925
  · exact no926
  · exact no927
#print axioms over896
end Twelve
