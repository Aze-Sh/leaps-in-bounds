import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick106 : Bins := [Fast.src106,Fast.src107,Fast.src108,Fast.src109,Fast.src110,Fast.src111,Fast.src112,Fast.src113,Fast.src114,Fast.src115,Fast.src116,Fast.src117,Fast.src118,Fast.src119,Fast.src120,Fast.src121,Fast.src122,Fast.src123,Fast.src124,Fast.src125,Fast.src126,Fast.src127,Fast.src128,Fast.src129]
theorem one106 : ([Fast.src106,Fast.src107,Fast.src108,Fast.src109] : Bins).all (closed opts3) := by decide +kernel
theorem one110 : ([Fast.src110,Fast.src111,Fast.src112,Fast.src113] : Bins).all (closed opts3) := by decide +kernel
theorem one114 : ([Fast.src114,Fast.src115,Fast.src116,Fast.src117] : Bins).all (closed opts3) := by decide +kernel
theorem one118 : ([Fast.src118,Fast.src119,Fast.src120,Fast.src121] : Bins).all (closed opts3) := by decide +kernel
theorem one122 : ([Fast.src122,Fast.src123,Fast.src124,Fast.src125] : Bins).all (closed opts3) := by decide +kernel
theorem one126 : ([Fast.src126,Fast.src127,Fast.src128,Fast.src129] : Bins).all (closed opts3) := by decide +kernel
theorem verified106 : ∀ s ∈ pick106, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src106,Fast.src107,Fast.src108,Fast.src109] : Bins) ++ (([Fast.src110,Fast.src111,Fast.src112,Fast.src113] : Bins) ++ ([Fast.src114,Fast.src115,Fast.src116,Fast.src117] : Bins))) ++ (([Fast.src118,Fast.src119,Fast.src120,Fast.src121] : Bins) ++ (([Fast.src122,Fast.src123,Fast.src124,Fast.src125] : Bins) ++ ([Fast.src126,Fast.src127,Fast.src128,Fast.src129] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one106),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one110),(List.all_eq_true.mp one114)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one118),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one122),(List.all_eq_true.mp one126)⟩)⟩)⟩)
#print axioms verified106
end Best
