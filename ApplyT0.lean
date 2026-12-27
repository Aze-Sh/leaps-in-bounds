import SimpleT0
import SimpleT20
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle0 : Bins := [seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,seed8,seed9,seed10,seed11,seed12,seed13,seed14,seed15,seed16,seed17,seed18,seed19,seed20,seed21,seed22,seed23,seed24,seed25,seed26,seed27,seed28,seed29,seed30,seed31]
theorem over0 : ∀ v ∈ bundle0, Fails v := by
  intro v m
  simp only [bundle0,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no0
  · exact no1
  · exact no2
  · exact no3
  · exact no4
  · exact no5
  · exact no6
  · exact no7
  · exact no8
  · exact no9
  · exact no10
  · exact no11
  · exact no12
  · exact no13
  · exact no14
  · exact no15
  · exact no16
  · exact no17
  · exact no18
  · exact no19
  · exact no20
  · exact no21
  · exact no22
  · exact no23
  · exact no24
  · exact no25
  · exact no26
  · exact no27
  · exact no28
  · exact no29
  · exact no30
  · exact no31
#print axioms over0
end Twelve
