import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick93 : Bins := [Fast.src93,Fast.src94,Fast.src95,Fast.src96,Fast.src97,Fast.src98,Fast.src99]
theorem one93 : ([Fast.src93,Fast.src94,Fast.src95,Fast.src96] : Bins).all (closed opts3) := by decide +kernel
theorem one97 : ([Fast.src97,Fast.src98,Fast.src99] : Bins).all (closed opts3) := by decide +kernel
theorem verified93 : ∀ s ∈ pick93, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src93,Fast.src94,Fast.src95,Fast.src96] : Bins) ++ ([Fast.src97,Fast.src98,Fast.src99] : Bins)), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one93),(List.all_eq_true.mp one97)⟩)
#print axioms verified93
end Best
