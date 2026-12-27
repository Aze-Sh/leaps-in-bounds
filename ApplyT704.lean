import SimpleT686
import SimpleT706
import SimpleT726
import BalanceT731
import BalanceT733
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle704 : Bins := [seed704,seed705,seed706,seed707,seed708,seed709,seed710,seed711,seed712,seed713,seed714,seed715,seed716,seed717,seed718,seed719,seed720,seed721,seed722,seed723,seed724,seed725,seed726,seed727,seed728,seed729,seed730,seed731,seed732,seed733,seed734,seed735]
theorem over704 : ∀ v ∈ bundle704, Fails v := by
  intro v m
  simp only [bundle704,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no704
  · exact no705
  · exact no706
  · exact no707
  · exact no708
  · exact no709
  · exact no710
  · exact no711
  · exact no712
  · exact no713
  · exact no714
  · exact no715
  · exact no716
  · exact no717
  · exact no718
  · exact no719
  · exact no720
  · exact no721
  · exact no722
  · exact no723
  · exact no724
  · exact no725
  · exact no726
  · exact no727
  · exact no728
  · exact no729
  · exact no730
  · exact no731
  · exact no732
  · exact no733
  · exact no734
  · exact no735
#print axioms over704
end Twelve
