import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick25 : Bins := [Fast.src25,Fast.src26,Fast.src27,Fast.src28,Fast.src29,Fast.src30,Fast.src31,Fast.src32,Fast.src33,Fast.src34,Fast.src35,Fast.src36,Fast.src37]
theorem one25 : ([Fast.src25,Fast.src26,Fast.src27,Fast.src28] : Bins).all (closed opts3) := by decide +kernel
theorem one29 : ([Fast.src29,Fast.src30,Fast.src31,Fast.src32] : Bins).all (closed opts3) := by decide +kernel
theorem one33 : ([Fast.src33,Fast.src34,Fast.src35,Fast.src36] : Bins).all (closed opts3) := by decide +kernel
theorem one37 : ([Fast.src37] : Bins).all (closed opts3) := by decide +kernel
theorem verified25 : ∀ s ∈ pick25, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src25,Fast.src26,Fast.src27,Fast.src28] : Bins) ++ ([Fast.src29,Fast.src30,Fast.src31,Fast.src32] : Bins)) ++ (([Fast.src33,Fast.src34,Fast.src35,Fast.src36] : Bins) ++ ([Fast.src37] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one25),(List.all_eq_true.mp one29)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one33),(List.all_eq_true.mp one37)⟩)⟩)
#print axioms verified25
end Best
