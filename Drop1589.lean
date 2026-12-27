import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1589 : Bins := [Fast.src1589,Fast.src1590,Fast.src1591,Fast.src1592,Fast.src1593,Fast.src1594,Fast.src1595,Fast.src1596,Fast.src1597,Fast.src1598,Fast.src1599,Fast.src1600,Fast.src1601,Fast.src1602]
theorem one1589 : ([Fast.src1589,Fast.src1590,Fast.src1591,Fast.src1592] : Bins).all (closed opts3) := by decide +kernel
theorem one1593 : ([Fast.src1593,Fast.src1594,Fast.src1595,Fast.src1596] : Bins).all (closed opts3) := by decide +kernel
theorem one1597 : ([Fast.src1597,Fast.src1598,Fast.src1599,Fast.src1600] : Bins).all (closed opts3) := by decide +kernel
theorem one1601 : ([Fast.src1601,Fast.src1602] : Bins).all (closed opts3) := by decide +kernel
theorem verified1589 : ∀ s ∈ pick1589, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1589,Fast.src1590,Fast.src1591,Fast.src1592] : Bins) ++ ([Fast.src1593,Fast.src1594,Fast.src1595,Fast.src1596] : Bins)) ++ (([Fast.src1597,Fast.src1598,Fast.src1599,Fast.src1600] : Bins) ++ ([Fast.src1601,Fast.src1602] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1589),(List.all_eq_true.mp one1593)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1597),(List.all_eq_true.mp one1601)⟩)⟩)
#print axioms verified1589
end Best
