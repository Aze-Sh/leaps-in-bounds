import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1540 : Bins := [Fast.src1540,Fast.src1541,Fast.src1542,Fast.src1543,Fast.src1544,Fast.src1545,Fast.src1546,Fast.src1547,Fast.src1548,Fast.src1549,Fast.src1550,Fast.src1551,Fast.src1552,Fast.src1553,Fast.src1554,Fast.src1555,Fast.src1556,Fast.src1557,Fast.src1558,Fast.src1559,Fast.src1560,Fast.src1561]
theorem one1540 : ([Fast.src1540,Fast.src1541,Fast.src1542,Fast.src1543] : Bins).all (closed opts3) := by decide +kernel
theorem one1544 : ([Fast.src1544,Fast.src1545,Fast.src1546,Fast.src1547] : Bins).all (closed opts3) := by decide +kernel
theorem one1548 : ([Fast.src1548,Fast.src1549,Fast.src1550,Fast.src1551] : Bins).all (closed opts3) := by decide +kernel
theorem one1552 : ([Fast.src1552,Fast.src1553,Fast.src1554,Fast.src1555] : Bins).all (closed opts3) := by decide +kernel
theorem one1556 : ([Fast.src1556,Fast.src1557,Fast.src1558,Fast.src1559] : Bins).all (closed opts3) := by decide +kernel
theorem one1560 : ([Fast.src1560,Fast.src1561] : Bins).all (closed opts3) := by decide +kernel
theorem verified1540 : ∀ s ∈ pick1540, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1540,Fast.src1541,Fast.src1542,Fast.src1543] : Bins) ++ (([Fast.src1544,Fast.src1545,Fast.src1546,Fast.src1547] : Bins) ++ ([Fast.src1548,Fast.src1549,Fast.src1550,Fast.src1551] : Bins))) ++ (([Fast.src1552,Fast.src1553,Fast.src1554,Fast.src1555] : Bins) ++ (([Fast.src1556,Fast.src1557,Fast.src1558,Fast.src1559] : Bins) ++ ([Fast.src1560,Fast.src1561] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1540),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1544),(List.all_eq_true.mp one1548)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1552),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1556),(List.all_eq_true.mp one1560)⟩)⟩)⟩)
#print axioms verified1540
end Best
