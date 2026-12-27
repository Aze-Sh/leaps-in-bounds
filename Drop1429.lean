import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1429 : Bins := [Fast.src1429,Fast.src1430,Fast.src1431,Fast.src1432,Fast.src1433,Fast.src1434,Fast.src1436,Fast.src1437,Fast.src1438,Fast.src1439,Fast.src1440,Fast.src1441,Fast.src1442]
theorem one1429 : ([Fast.src1429,Fast.src1430,Fast.src1431,Fast.src1432] : Bins).all (closed opts3) := by decide +kernel
theorem one1433 : ([Fast.src1433,Fast.src1434,Fast.src1436,Fast.src1437] : Bins).all (closed opts3) := by decide +kernel
theorem one1438 : ([Fast.src1438,Fast.src1439,Fast.src1440,Fast.src1441] : Bins).all (closed opts3) := by decide +kernel
theorem one1442 : ([Fast.src1442] : Bins).all (closed opts3) := by decide +kernel
theorem verified1429 : ∀ s ∈ pick1429, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1429,Fast.src1430,Fast.src1431,Fast.src1432] : Bins) ++ ([Fast.src1433,Fast.src1434,Fast.src1436,Fast.src1437] : Bins)) ++ (([Fast.src1438,Fast.src1439,Fast.src1440,Fast.src1441] : Bins) ++ ([Fast.src1442] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1429),(List.all_eq_true.mp one1433)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1438),(List.all_eq_true.mp one1442)⟩)⟩)
#print axioms verified1429
end Best
