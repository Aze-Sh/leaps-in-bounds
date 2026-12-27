import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1527 : Bins := [Fast.src1527,Fast.src1528,Fast.src1529,Fast.src1530,Fast.src1531,Fast.src1532,Fast.src1533,Fast.src1534,Fast.src1535,Fast.src1536,Fast.src1537,Fast.src1538,Fast.src1539]
theorem one1527 : ([Fast.src1527,Fast.src1528,Fast.src1529,Fast.src1530] : Bins).all (closed opts3) := by decide +kernel
theorem one1531 : ([Fast.src1531,Fast.src1532,Fast.src1533,Fast.src1534] : Bins).all (closed opts3) := by decide +kernel
theorem one1535 : ([Fast.src1535,Fast.src1536,Fast.src1537,Fast.src1538] : Bins).all (closed opts3) := by decide +kernel
theorem one1539 : ([Fast.src1539] : Bins).all (closed opts3) := by decide +kernel
theorem verified1527 : ∀ s ∈ pick1527, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1527,Fast.src1528,Fast.src1529,Fast.src1530] : Bins) ++ ([Fast.src1531,Fast.src1532,Fast.src1533,Fast.src1534] : Bins)) ++ (([Fast.src1535,Fast.src1536,Fast.src1537,Fast.src1538] : Bins) ++ ([Fast.src1539] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1527),(List.all_eq_true.mp one1531)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1535),(List.all_eq_true.mp one1539)⟩)⟩)
#print axioms verified1527
end Best
