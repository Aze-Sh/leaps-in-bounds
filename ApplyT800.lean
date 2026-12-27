import SimpleT790
import SimpleT810
import SimpleT830
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle800 : Bins := [seed800,seed801,seed802,seed803,seed804,seed805,seed806,seed807,seed808,seed809,seed810,seed811,seed812,seed813,seed814,seed815,seed816,seed817,seed818,seed819,seed820,seed821,seed822,seed823,seed824,seed825,seed826,seed827,seed828,seed829,seed830,seed831]
theorem over800 : ∀ v ∈ bundle800, Fails v := by
  intro v m
  simp only [bundle800,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no800
  · exact no801
  · exact no802
  · exact no803
  · exact no804
  · exact no805
  · exact no806
  · exact no807
  · exact no808
  · exact no809
  · exact no810
  · exact no811
  · exact no812
  · exact no813
  · exact no814
  · exact no815
  · exact no816
  · exact no817
  · exact no818
  · exact no819
  · exact no820
  · exact no821
  · exact no822
  · exact no823
  · exact no824
  · exact no825
  · exact no826
  · exact no827
  · exact no828
  · exact no829
  · exact no830
  · exact no831
#print axioms over800
end Twelve
