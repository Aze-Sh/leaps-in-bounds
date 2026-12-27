import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1562 : Bins := [Fast.src1562,Fast.src1563,Fast.src1564,Fast.src1565,Fast.src1566,Fast.src1567,Fast.src1568,Fast.src1569,Fast.src1570,Fast.src1571,Fast.src1572,Fast.src1573,Fast.src1574]
theorem one1562 : ([Fast.src1562,Fast.src1563,Fast.src1564,Fast.src1565] : Bins).all (closed opts3) := by decide +kernel
theorem one1566 : ([Fast.src1566,Fast.src1567,Fast.src1568,Fast.src1569] : Bins).all (closed opts3) := by decide +kernel
theorem one1570 : ([Fast.src1570,Fast.src1571,Fast.src1572,Fast.src1573] : Bins).all (closed opts3) := by decide +kernel
theorem one1574 : ([Fast.src1574] : Bins).all (closed opts3) := by decide +kernel
theorem verified1562 : ∀ s ∈ pick1562, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1562,Fast.src1563,Fast.src1564,Fast.src1565] : Bins) ++ ([Fast.src1566,Fast.src1567,Fast.src1568,Fast.src1569] : Bins)) ++ (([Fast.src1570,Fast.src1571,Fast.src1572,Fast.src1573] : Bins) ++ ([Fast.src1574] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1562),(List.all_eq_true.mp one1566)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1570),(List.all_eq_true.mp one1574)⟩)⟩)
#print axioms verified1562
end Best
