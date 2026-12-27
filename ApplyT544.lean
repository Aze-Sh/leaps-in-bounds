import SimpleT526
import SimpleT546
import SimpleT566
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle544 : Bins := [seed544,seed545,seed546,seed547,seed548,seed549,seed550,seed551,seed552,seed553,seed554,seed555,seed556,seed557,seed558,seed559,seed560,seed561,seed562,seed563,seed564,seed565,seed566,seed567,seed568,seed569,seed570,seed571,seed572,seed573,seed574,seed575]
theorem over544 : ∀ v ∈ bundle544, Fails v := by
  intro v m
  simp only [bundle544,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no544
  · exact no545
  · exact no546
  · exact no547
  · exact no548
  · exact no549
  · exact no550
  · exact no551
  · exact no552
  · exact no553
  · exact no554
  · exact no555
  · exact no556
  · exact no557
  · exact no558
  · exact no559
  · exact no560
  · exact no561
  · exact no562
  · exact no563
  · exact no564
  · exact no565
  · exact no566
  · exact no567
  · exact no568
  · exact no569
  · exact no570
  · exact no571
  · exact no572
  · exact no573
  · exact no574
  · exact no575
#print axioms over544
end Twelve
