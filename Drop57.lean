import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick57 : Bins := [Fast.src57,Fast.src58,Fast.src59,Fast.src60,Fast.src61,Fast.src62]
theorem one57 : ([Fast.src57,Fast.src58,Fast.src59,Fast.src60] : Bins).all (closed opts3) := by decide +kernel
theorem one61 : ([Fast.src61,Fast.src62] : Bins).all (closed opts3) := by decide +kernel
theorem verified57 : ∀ s ∈ pick57, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src57,Fast.src58,Fast.src59,Fast.src60] : Bins) ++ ([Fast.src61,Fast.src62] : Bins)), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one57),(List.all_eq_true.mp one61)⟩)
#print axioms verified57
end Best
