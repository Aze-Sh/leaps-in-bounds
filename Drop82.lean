import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick82 : Bins := [Fast.src82,Fast.src83,Fast.src84,Fast.src85,Fast.src86,Fast.src87,Fast.src88,Fast.src89,Fast.src90,Fast.src91,Fast.src92]
theorem one82 : ([Fast.src82,Fast.src83,Fast.src84,Fast.src85] : Bins).all (closed opts3) := by decide +kernel
theorem one86 : ([Fast.src86,Fast.src87,Fast.src88,Fast.src89] : Bins).all (closed opts3) := by decide +kernel
theorem one90 : ([Fast.src90,Fast.src91,Fast.src92] : Bins).all (closed opts3) := by decide +kernel
theorem verified82 : ∀ s ∈ pick82, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src82,Fast.src83,Fast.src84,Fast.src85] : Bins) ++ (([Fast.src86,Fast.src87,Fast.src88,Fast.src89] : Bins) ++ ([Fast.src90,Fast.src91,Fast.src92] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one82),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one86),(List.all_eq_true.mp one90)⟩)⟩)
#print axioms verified82
end Best
