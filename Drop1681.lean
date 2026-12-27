import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1681 : Bins := [Fast.src1681,Fast.src1682,Fast.src1683,Fast.src1684,Fast.src1685,Fast.src1686,Fast.src1687,Fast.src1688,Fast.src1689,Fast.src1690,Fast.src1691,Fast.src1692,Fast.src1693]
theorem one1681 : ([Fast.src1681,Fast.src1682,Fast.src1683,Fast.src1684] : Bins).all (closed opts3) := by decide +kernel
theorem one1685 : ([Fast.src1685,Fast.src1686,Fast.src1687,Fast.src1688] : Bins).all (closed opts3) := by decide +kernel
theorem one1689 : ([Fast.src1689,Fast.src1690,Fast.src1691,Fast.src1692] : Bins).all (closed opts3) := by decide +kernel
theorem one1693 : ([Fast.src1693] : Bins).all (closed opts3) := by decide +kernel
theorem verified1681 : ∀ s ∈ pick1681, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1681,Fast.src1682,Fast.src1683,Fast.src1684] : Bins) ++ ([Fast.src1685,Fast.src1686,Fast.src1687,Fast.src1688] : Bins)) ++ (([Fast.src1689,Fast.src1690,Fast.src1691,Fast.src1692] : Bins) ++ ([Fast.src1693] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1681),(List.all_eq_true.mp one1685)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1689),(List.all_eq_true.mp one1693)⟩)⟩)
#print axioms verified1681
end Best
