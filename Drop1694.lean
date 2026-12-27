import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1694 : Bins := [Fast.src1694]
theorem one1694 : ([Fast.src1694] : Bins).all (closed opts3) := by decide +kernel
theorem verified1694 : ∀ s ∈ pick1694, closed opts3 s = true := by
  change ∀ s ∈ ([Fast.src1694] : Bins), closed opts3 s = true
  exact (List.all_eq_true.mp one1694)
#print axioms verified1694
end Best
