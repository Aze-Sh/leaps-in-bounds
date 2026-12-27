import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick100 : Bins := [Fast.src100,Fast.src101,Fast.src102,Fast.src103,Fast.src104,Fast.src105]
theorem one100 : ([Fast.src100,Fast.src101,Fast.src102,Fast.src103] : Bins).all (closed opts3) := by decide +kernel
theorem one104 : ([Fast.src104,Fast.src105] : Bins).all (closed opts3) := by decide +kernel
theorem verified100 : ∀ s ∈ pick100, closed opts3 s = true := by
  change ∀ s ∈ (([Fast.src100,Fast.src101,Fast.src102,Fast.src103] : Bins) ++ ([Fast.src104,Fast.src105] : Bins)), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one100),(List.all_eq_true.mp one104)⟩)
#print axioms verified100
end Best
