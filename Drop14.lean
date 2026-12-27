import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick14 : Bins := [Fast.src14,Fast.src15,Fast.src16,Fast.src17,Fast.src18,Fast.src19,Fast.src20,Fast.src21,Fast.src22,Fast.src23,Fast.src24]
theorem one14 : ([Fast.src14,Fast.src15,Fast.src16,Fast.src17] : Bins).all (closed opts3) := by decide +kernel
theorem one18 : ([Fast.src18,Fast.src19,Fast.src20,Fast.src21] : Bins).all (closed opts3) := by decide +kernel
theorem one22 : ([Fast.src22,Fast.src23,Fast.src24] : Bins).all (closed opts3) := by decide +kernel
theorem verified14 : ∀ s ∈ pick14, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src14,Fast.src15,Fast.src16,Fast.src17] : Bins) ++ (([Fast.src18,Fast.src19,Fast.src20,Fast.src21] : Bins) ++ ([Fast.src22,Fast.src23,Fast.src24] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one14),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one18),(List.all_eq_true.mp one22)⟩)⟩)
#print axioms verified14
end Best
