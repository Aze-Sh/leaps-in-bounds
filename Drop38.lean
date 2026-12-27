import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick38 : Bins := [Fast.src38,Fast.src39,Fast.src40,Fast.src41,Fast.src42,Fast.src43,Fast.src44,Fast.src45,Fast.src46,Fast.src47,Fast.src48]
theorem one38 : ([Fast.src38,Fast.src39,Fast.src40,Fast.src41] : Bins).all (closed opts3) := by decide +kernel
theorem one42 : ([Fast.src42,Fast.src43,Fast.src44,Fast.src45] : Bins).all (closed opts3) := by decide +kernel
theorem one46 : ([Fast.src46,Fast.src47,Fast.src48] : Bins).all (closed opts3) := by decide +kernel
theorem verified38 : ∀ s ∈ pick38, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src38,Fast.src39,Fast.src40,Fast.src41] : Bins) ++ (([Fast.src42,Fast.src43,Fast.src44,Fast.src45] : Bins) ++ ([Fast.src46,Fast.src47,Fast.src48] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one38),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one42),(List.all_eq_true.mp one46)⟩)⟩)
#print axioms verified38
end Best
