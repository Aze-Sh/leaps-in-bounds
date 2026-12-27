import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick865 : Bins := [Fast.src865,Fast.src866,Fast.src867,Fast.src868,Fast.src869,Fast.src870,Fast.src871,Fast.src872,Fast.src873,Fast.src874,Fast.src875,Fast.src876,Fast.src877,Fast.src878,Fast.src879,Fast.src880,Fast.src881,Fast.src882,Fast.src883,Fast.src884,Fast.src885,Fast.src886,Fast.src887,Fast.src888,Fast.src889,Fast.src890,Fast.src891,Fast.src892,Fast.src893,Fast.src894,Fast.src895,Fast.src896,Fast.src897,Fast.src898,Fast.src899,Fast.src900,Fast.src901,Fast.src902,Fast.src903,Fast.src904,Fast.src905,Fast.src906,Fast.src907,Fast.src908,Fast.src909,Fast.src910,Fast.src911,Fast.src912]
theorem one865 : ([Fast.src865,Fast.src866,Fast.src867,Fast.src868] : Bins).all (closed opts3) := by decide +kernel
theorem one869 : ([Fast.src869,Fast.src870,Fast.src871,Fast.src872] : Bins).all (closed opts3) := by decide +kernel
theorem one873 : ([Fast.src873,Fast.src874,Fast.src875,Fast.src876] : Bins).all (closed opts3) := by decide +kernel
theorem one877 : ([Fast.src877,Fast.src878,Fast.src879,Fast.src880] : Bins).all (closed opts3) := by decide +kernel
theorem one881 : ([Fast.src881,Fast.src882,Fast.src883,Fast.src884] : Bins).all (closed opts3) := by decide +kernel
theorem one885 : ([Fast.src885,Fast.src886,Fast.src887,Fast.src888] : Bins).all (closed opts3) := by decide +kernel
theorem one889 : ([Fast.src889,Fast.src890,Fast.src891,Fast.src892] : Bins).all (closed opts3) := by decide +kernel
theorem one893 : ([Fast.src893,Fast.src894,Fast.src895,Fast.src896] : Bins).all (closed opts3) := by decide +kernel
theorem one897 : ([Fast.src897,Fast.src898,Fast.src899,Fast.src900] : Bins).all (closed opts3) := by decide +kernel
theorem one901 : ([Fast.src901,Fast.src902,Fast.src903,Fast.src904] : Bins).all (closed opts3) := by decide +kernel
theorem one905 : ([Fast.src905,Fast.src906,Fast.src907,Fast.src908] : Bins).all (closed opts3) := by decide +kernel
theorem one909 : ([Fast.src909,Fast.src910,Fast.src911,Fast.src912] : Bins).all (closed opts3) := by decide +kernel
theorem verified865 : ∀ s ∈ pick865, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src865,Fast.src866,Fast.src867,Fast.src868] : Bins) ++ (([Fast.src869,Fast.src870,Fast.src871,Fast.src872] : Bins) ++ ([Fast.src873,Fast.src874,Fast.src875,Fast.src876] : Bins))) ++ (([Fast.src877,Fast.src878,Fast.src879,Fast.src880] : Bins) ++ (([Fast.src881,Fast.src882,Fast.src883,Fast.src884] : Bins) ++ ([Fast.src885,Fast.src886,Fast.src887,Fast.src888] : Bins)))) ++ ((([Fast.src889,Fast.src890,Fast.src891,Fast.src892] : Bins) ++ (([Fast.src893,Fast.src894,Fast.src895,Fast.src896] : Bins) ++ ([Fast.src897,Fast.src898,Fast.src899,Fast.src900] : Bins))) ++ (([Fast.src901,Fast.src902,Fast.src903,Fast.src904] : Bins) ++ (([Fast.src905,Fast.src906,Fast.src907,Fast.src908] : Bins) ++ ([Fast.src909,Fast.src910,Fast.src911,Fast.src912] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one865),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one869),(List.all_eq_true.mp one873)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one877),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one881),(List.all_eq_true.mp one885)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one889),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one893),(List.all_eq_true.mp one897)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one901),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one905),(List.all_eq_true.mp one909)⟩)⟩)⟩)⟩)
#print axioms verified865
end Best
