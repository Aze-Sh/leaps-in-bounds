import SimpleT666
import SimpleT686
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle672 : Bins := [seed672,seed673,seed674,seed675,seed676,seed677,seed678,seed679,seed680,seed681,seed682,seed683,seed684,seed685,seed686,seed687,seed688,seed689,seed690,seed691,seed692,seed693,seed694,seed695,seed696,seed697,seed698,seed699,seed700,seed701,seed702,seed703]
theorem over672 : ∀ v ∈ bundle672, Fails v := by
  intro v m
  simp only [bundle672,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no672
  · exact no673
  · exact no674
  · exact no675
  · exact no676
  · exact no677
  · exact no678
  · exact no679
  · exact no680
  · exact no681
  · exact no682
  · exact no683
  · exact no684
  · exact no685
  · exact no686
  · exact no687
  · exact no688
  · exact no689
  · exact no690
  · exact no691
  · exact no692
  · exact no693
  · exact no694
  · exact no695
  · exact no696
  · exact no697
  · exact no698
  · exact no699
  · exact no700
  · exact no701
  · exact no702
  · exact no703
#print axioms over672
end Twelve
