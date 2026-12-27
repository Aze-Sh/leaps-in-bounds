import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1649 : Bins := [Fast.src1649,Fast.src1650,Fast.src1651,Fast.src1652,Fast.src1653,Fast.src1654,Fast.src1655,Fast.src1656,Fast.src1657,Fast.src1658,Fast.src1659,Fast.src1661,Fast.src1662,Fast.src1663,Fast.src1664,Fast.src1665,Fast.src1666,Fast.src1667,Fast.src1668,Fast.src1669]
theorem one1649 : ([Fast.src1649,Fast.src1650,Fast.src1651,Fast.src1652] : Bins).all (closed opts3) := by decide +kernel
theorem one1653 : ([Fast.src1653,Fast.src1654,Fast.src1655,Fast.src1656] : Bins).all (closed opts3) := by decide +kernel
theorem one1657 : ([Fast.src1657,Fast.src1658,Fast.src1659,Fast.src1661] : Bins).all (closed opts3) := by decide +kernel
theorem one1662 : ([Fast.src1662,Fast.src1663,Fast.src1664,Fast.src1665] : Bins).all (closed opts3) := by decide +kernel
theorem one1666 : ([Fast.src1666,Fast.src1667,Fast.src1668,Fast.src1669] : Bins).all (closed opts3) := by decide +kernel
theorem verified1649 : ∀ s ∈ pick1649, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1649,Fast.src1650,Fast.src1651,Fast.src1652] : Bins) ++ ([Fast.src1653,Fast.src1654,Fast.src1655,Fast.src1656] : Bins)) ++ (([Fast.src1657,Fast.src1658,Fast.src1659,Fast.src1661] : Bins) ++ (([Fast.src1662,Fast.src1663,Fast.src1664,Fast.src1665] : Bins) ++ ([Fast.src1666,Fast.src1667,Fast.src1668,Fast.src1669] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1649),(List.all_eq_true.mp one1653)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1657),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1662),(List.all_eq_true.mp one1666)⟩)⟩)⟩)
#print axioms verified1649
end Best
