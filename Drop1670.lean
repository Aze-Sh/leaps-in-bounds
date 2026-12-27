import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1670 : Bins := [Fast.src1670,Fast.src1671,Fast.src1672,Fast.src1673,Fast.src1674,Fast.src1675,Fast.src1676,Fast.src1677,Fast.src1678,Fast.src1679,Fast.src1680]
theorem one1670 : ([Fast.src1670,Fast.src1671,Fast.src1672,Fast.src1673] : Bins).all (closed opts3) := by decide +kernel
theorem one1674 : ([Fast.src1674,Fast.src1675,Fast.src1676,Fast.src1677] : Bins).all (closed opts3) := by decide +kernel
theorem one1678 : ([Fast.src1678,Fast.src1679,Fast.src1680] : Bins).all (closed opts3) := by decide +kernel
theorem verified1670 : ∀ s ∈ pick1670, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src1670,Fast.src1671,Fast.src1672,Fast.src1673] : Bins) ++ (([Fast.src1674,Fast.src1675,Fast.src1676,Fast.src1677] : Bins) ++ ([Fast.src1678,Fast.src1679,Fast.src1680] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1670),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1674),(List.all_eq_true.mp one1678)⟩)⟩)
#print axioms verified1670
end Best
