import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick63 : Bins := [Fast.src63,Fast.src64,Fast.src65,Fast.src66,Fast.src67,Fast.src68,Fast.src69,Fast.src70,Fast.src71,Fast.src72]
theorem one63 : ([Fast.src63,Fast.src64,Fast.src65,Fast.src66] : Bins).all (closed opts3) := by decide +kernel
theorem one67 : ([Fast.src67,Fast.src68,Fast.src69,Fast.src70] : Bins).all (closed opts3) := by decide +kernel
theorem one71 : ([Fast.src71,Fast.src72] : Bins).all (closed opts3) := by decide +kernel
theorem verified63 : ∀ s ∈ pick63, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src63,Fast.src64,Fast.src65,Fast.src66] : Bins) ++ (([Fast.src67,Fast.src68,Fast.src69,Fast.src70] : Bins) ++ ([Fast.src71,Fast.src72] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one63),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one67),(List.all_eq_true.mp one71)⟩)⟩)
#print axioms verified63
end Best
