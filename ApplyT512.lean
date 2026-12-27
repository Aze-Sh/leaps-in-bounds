import SimpleT506
import SimpleT526
namespace Twelve
open F5 Rising
set_option maxHeartbeats 270000000
set_option maxRecDepth 95000
def bundle512 : Bins := [seed512,seed513,seed514,seed515,seed516,seed517,seed518,seed519,seed520,seed521,seed522,seed523,seed524,seed525,seed526,seed527,seed528,seed529,seed530,seed531,seed532,seed533,seed534,seed535,seed536,seed537,seed538,seed539,seed540,seed541,seed542,seed543]
theorem over512 : ∀ v ∈ bundle512, Fails v := by
  intro v m
  simp only [bundle512,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no512
  · exact no513
  · exact no514
  · exact no515
  · exact no516
  · exact no517
  · exact no518
  · exact no519
  · exact no520
  · exact no521
  · exact no522
  · exact no523
  · exact no524
  · exact no525
  · exact no526
  · exact no527
  · exact no528
  · exact no529
  · exact no530
  · exact no531
  · exact no532
  · exact no533
  · exact no534
  · exact no535
  · exact no536
  · exact no537
  · exact no538
  · exact no539
  · exact no540
  · exact no541
  · exact no542
  · exact no543
#print axioms over512
end Twelve
