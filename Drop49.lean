import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick49 : Bins := [Fast.src49,Fast.src50,Fast.src51,Fast.src52,Fast.src53,Fast.src54,Fast.src55,Fast.src56]
theorem one49 : ([Fast.src49,Fast.src50,Fast.src51,Fast.src52] : Bins).all (closed opts3) := by decide +kernel
theorem one53 : ([Fast.src53,Fast.src54,Fast.src55,Fast.src56] : Bins).all (closed opts3) := by decide +kernel
theorem verified49 : ∀ s ∈ pick49, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src49,Fast.src50,Fast.src51,Fast.src52] : Bins) ++ ([Fast.src53,Fast.src54,Fast.src55,Fast.src56] : Bins)), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one49),(List.all_eq_true.mp one53)⟩)
#print axioms verified49
end Best
