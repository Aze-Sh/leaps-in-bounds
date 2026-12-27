import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1575 : Bins := [Fast.src1575,Fast.src1576,Fast.src1577,Fast.src1578,Fast.src1579,Fast.src1580,Fast.src1581,Fast.src1582,Fast.src1583,Fast.src1584,Fast.src1585,Fast.src1586,Fast.src1587,Fast.src1588]
theorem one1575 : ([Fast.src1575,Fast.src1576,Fast.src1577,Fast.src1578] : Bins).all (closed opts3) := by decide +kernel
theorem one1579 : ([Fast.src1579,Fast.src1580,Fast.src1581,Fast.src1582] : Bins).all (closed opts3) := by decide +kernel
theorem one1583 : ([Fast.src1583,Fast.src1584,Fast.src1585,Fast.src1586] : Bins).all (closed opts3) := by decide +kernel
theorem one1587 : ([Fast.src1587,Fast.src1588] : Bins).all (closed opts3) := by decide +kernel
theorem verified1575 : ∀ s ∈ pick1575, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1575,Fast.src1576,Fast.src1577,Fast.src1578] : Bins) ++ ([Fast.src1579,Fast.src1580,Fast.src1581,Fast.src1582] : Bins)) ++ (([Fast.src1583,Fast.src1584,Fast.src1585,Fast.src1586] : Bins) ++ ([Fast.src1587,Fast.src1588] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1575),(List.all_eq_true.mp one1579)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1583),(List.all_eq_true.mp one1587)⟩)⟩)
#print axioms verified1575
end Best
