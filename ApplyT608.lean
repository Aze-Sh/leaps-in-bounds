import SimpleT606
import SimpleT626
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle608 : Bins := [seed608,seed609,seed610,seed611,seed612,seed613,seed614,seed615,seed616,seed617,seed618,seed619,seed620,seed621,seed622,seed623,seed624,seed625,seed626,seed627,seed628,seed629,seed630,seed631,seed632,seed633,seed634,seed635,seed636,seed637,seed638,seed639]
theorem over608 : ∀ v ∈ bundle608, Fails v := by
  intro v m
  simp only [bundle608,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no608
  · exact no609
  · exact no610
  · exact no611
  · exact no612
  · exact no613
  · exact no614
  · exact no615
  · exact no616
  · exact no617
  · exact no618
  · exact no619
  · exact no620
  · exact no621
  · exact no622
  · exact no623
  · exact no624
  · exact no625
  · exact no626
  · exact no627
  · exact no628
  · exact no629
  · exact no630
  · exact no631
  · exact no632
  · exact no633
  · exact no634
  · exact no635
  · exact no636
  · exact no637
  · exact no638
  · exact no639
#print axioms over608
end Twelve
