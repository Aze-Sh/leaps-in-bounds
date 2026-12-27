import SimpleT726
import BalanceT743
import SimpleT749
import BalanceT751
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle736 : Bins := [seed736,seed737,seed738,seed739,seed740,seed741,seed742,seed743,seed744,seed745,seed746,seed747,seed748,seed749,seed750,seed751,seed752,seed753,seed754,seed755,seed756,seed757,seed758,seed759,seed760,seed761,seed762,seed763,seed764,seed765,seed766,seed767]
theorem over736 : ∀ v ∈ bundle736, Fails v := by
  intro v m
  simp only [bundle736,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no736
  · exact no737
  · exact no738
  · exact no739
  · exact no740
  · exact no741
  · exact no742
  · exact no743
  · exact no744
  · exact no745
  · exact no746
  · exact no747
  · exact no748
  · exact no749
  · exact no750
  · exact no751
  · exact no752
  · exact no753
  · exact no754
  · exact no755
  · exact no756
  · exact no757
  · exact no758
  · exact no759
  · exact no760
  · exact no761
  · exact no762
  · exact no763
  · exact no764
  · exact no765
  · exact no766
  · exact no767
#print axioms over736
end Twelve
