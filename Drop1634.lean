import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1634 : Bins := [Fast.src1634,Fast.src1635,Fast.src1636,Fast.src1637,Fast.src1638,Fast.src1639,Fast.src1640,Fast.src1641,Fast.src1642,Fast.src1643,Fast.src1644,Fast.src1645,Fast.src1646,Fast.src1647,Fast.src1648]
theorem one1634 : ([Fast.src1634,Fast.src1635,Fast.src1636,Fast.src1637] : Bins).all (closed opts3) := by decide +kernel
theorem one1638 : ([Fast.src1638,Fast.src1639,Fast.src1640,Fast.src1641] : Bins).all (closed opts3) := by decide +kernel
theorem one1642 : ([Fast.src1642,Fast.src1643,Fast.src1644,Fast.src1645] : Bins).all (closed opts3) := by decide +kernel
theorem one1646 : ([Fast.src1646,Fast.src1647,Fast.src1648] : Bins).all (closed opts3) := by decide +kernel
theorem verified1634 : ∀ s ∈ pick1634, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1634,Fast.src1635,Fast.src1636,Fast.src1637] : Bins) ++ ([Fast.src1638,Fast.src1639,Fast.src1640,Fast.src1641] : Bins)) ++ (([Fast.src1642,Fast.src1643,Fast.src1644,Fast.src1645] : Bins) ++ ([Fast.src1646,Fast.src1647,Fast.src1648] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1634),(List.all_eq_true.mp one1638)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1642),(List.all_eq_true.mp one1646)⟩)⟩)
#print axioms verified1634
end Best
