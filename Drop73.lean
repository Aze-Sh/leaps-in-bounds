import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick73 : Bins := [Fast.src73,Fast.src74,Fast.src75,Fast.src76,Fast.src77,Fast.src78,Fast.src79,Fast.src80,Fast.src81]
theorem one73 : ([Fast.src73,Fast.src74,Fast.src75,Fast.src76] : Bins).all (closed opts3) := by decide +kernel
theorem one77 : ([Fast.src77,Fast.src78,Fast.src79,Fast.src80] : Bins).all (closed opts3) := by decide +kernel
theorem one81 : ([Fast.src81] : Bins).all (closed opts3) := by decide +kernel
theorem verified73 : ∀ s ∈ pick73, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src73,Fast.src74,Fast.src75,Fast.src76] : Bins) ++ (([Fast.src77,Fast.src78,Fast.src79,Fast.src80] : Bins) ++ ([Fast.src81] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one73),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one77),(List.all_eq_true.mp one81)⟩)⟩)
#print axioms verified73
end Best
