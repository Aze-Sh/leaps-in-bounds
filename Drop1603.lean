import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1603 : Bins := [Fast.src1603,Fast.src1604,Fast.src1605,Fast.src1606,Fast.src1607,Fast.src1608,Fast.src1609,Fast.src1610,Fast.src1611,Fast.src1613,Fast.src1614,Fast.src1615,Fast.src1616,Fast.src1617]
theorem one1603 : ([Fast.src1603,Fast.src1604,Fast.src1605,Fast.src1606] : Bins).all (closed opts3) := by decide +kernel
theorem one1607 : ([Fast.src1607,Fast.src1608,Fast.src1609,Fast.src1610] : Bins).all (closed opts3) := by decide +kernel
theorem one1611 : ([Fast.src1611,Fast.src1613,Fast.src1614,Fast.src1615] : Bins).all (closed opts3) := by decide +kernel
theorem one1616 : ([Fast.src1616,Fast.src1617] : Bins).all (closed opts3) := by decide +kernel
theorem verified1603 : ∀ s ∈ pick1603, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1603,Fast.src1604,Fast.src1605,Fast.src1606] : Bins) ++ ([Fast.src1607,Fast.src1608,Fast.src1609,Fast.src1610] : Bins)) ++ (([Fast.src1611,Fast.src1613,Fast.src1614,Fast.src1615] : Bins) ++ ([Fast.src1616,Fast.src1617] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1603),(List.all_eq_true.mp one1607)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1611),(List.all_eq_true.mp one1616)⟩)⟩)
#print axioms verified1603
end Best
