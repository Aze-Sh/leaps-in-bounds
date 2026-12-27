import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1480 : Bins := [Fast.src1480,Fast.src1481,Fast.src1482,Fast.src1483,Fast.src1484,Fast.src1485,Fast.src1486,Fast.src1487,Fast.src1488,Fast.src1489,Fast.src1490,Fast.src1491,Fast.src1492,Fast.src1493,Fast.src1494,Fast.src1495,Fast.src1496,Fast.src1497,Fast.src1498,Fast.src1499,Fast.src1500,Fast.src1501,Fast.src1502,Fast.src1503,Fast.src1504,Fast.src1505]
theorem one1480 : ([Fast.src1480,Fast.src1481,Fast.src1482,Fast.src1483] : Bins).all (closed opts3) := by decide +kernel
theorem one1484 : ([Fast.src1484,Fast.src1485,Fast.src1486,Fast.src1487] : Bins).all (closed opts3) := by decide +kernel
theorem one1488 : ([Fast.src1488,Fast.src1489,Fast.src1490,Fast.src1491] : Bins).all (closed opts3) := by decide +kernel
theorem one1492 : ([Fast.src1492,Fast.src1493,Fast.src1494,Fast.src1495] : Bins).all (closed opts3) := by decide +kernel
theorem one1496 : ([Fast.src1496,Fast.src1497,Fast.src1498,Fast.src1499] : Bins).all (closed opts3) := by decide +kernel
theorem one1500 : ([Fast.src1500,Fast.src1501,Fast.src1502,Fast.src1503] : Bins).all (closed opts3) := by decide +kernel
theorem one1504 : ([Fast.src1504,Fast.src1505] : Bins).all (closed opts3) := by decide +kernel
theorem verified1480 : ∀ s ∈ pick1480, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1480,Fast.src1481,Fast.src1482,Fast.src1483] : Bins) ++ (([Fast.src1484,Fast.src1485,Fast.src1486,Fast.src1487] : Bins) ++ ([Fast.src1488,Fast.src1489,Fast.src1490,Fast.src1491] : Bins))) ++ ((([Fast.src1492,Fast.src1493,Fast.src1494,Fast.src1495] : Bins) ++ ([Fast.src1496,Fast.src1497,Fast.src1498,Fast.src1499] : Bins)) ++ (([Fast.src1500,Fast.src1501,Fast.src1502,Fast.src1503] : Bins) ++ ([Fast.src1504,Fast.src1505] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1480),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1484),(List.all_eq_true.mp one1488)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1492),(List.all_eq_true.mp one1496)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1500),(List.all_eq_true.mp one1504)⟩)⟩)⟩)
#print axioms verified1480
end Best
