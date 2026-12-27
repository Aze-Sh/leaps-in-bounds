import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1 : Bins := [Fast.src1,Fast.src2,Fast.src3,Fast.src4,Fast.src5,Fast.src6,Fast.src7,Fast.src8,Fast.src9,Fast.src10,Fast.src11,Fast.src12,Fast.src13]
theorem one1 : ([Fast.src1,Fast.src2,Fast.src3,Fast.src4] : Bins).all (closed opts3) := by decide +kernel
theorem one5 : ([Fast.src5,Fast.src6,Fast.src7,Fast.src8] : Bins).all (closed opts3) := by decide +kernel
theorem one9 : ([Fast.src9,Fast.src10,Fast.src11,Fast.src12] : Bins).all (closed opts3) := by decide +kernel
theorem one13 : ([Fast.src13] : Bins).all (closed opts3) := by decide +kernel
theorem verified1 : ∀ s ∈ pick1, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1,Fast.src2,Fast.src3,Fast.src4] : Bins) ++ ([Fast.src5,Fast.src6,Fast.src7,Fast.src8] : Bins)) ++ (([Fast.src9,Fast.src10,Fast.src11,Fast.src12] : Bins) ++ ([Fast.src13] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1),(List.all_eq_true.mp one5)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one9),(List.all_eq_true.mp one13)⟩)⟩)
#print axioms verified1
end Best
