import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1618 : Bins := [Fast.src1618,Fast.src1619,Fast.src1620,Fast.src1621,Fast.src1622,Fast.src1623,Fast.src1624,Fast.src1625,Fast.src1626,Fast.src1627,Fast.src1628,Fast.src1629,Fast.src1630,Fast.src1631,Fast.src1632,Fast.src1633]
theorem one1618 : ([Fast.src1618,Fast.src1619,Fast.src1620,Fast.src1621] : Bins).all (closed opts3) := by decide +kernel
theorem one1622 : ([Fast.src1622,Fast.src1623,Fast.src1624,Fast.src1625] : Bins).all (closed opts3) := by decide +kernel
theorem one1626 : ([Fast.src1626,Fast.src1627,Fast.src1628,Fast.src1629] : Bins).all (closed opts3) := by decide +kernel
theorem one1630 : ([Fast.src1630,Fast.src1631,Fast.src1632,Fast.src1633] : Bins).all (closed opts3) := by decide +kernel
theorem verified1618 : ∀ s ∈ pick1618, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1618,Fast.src1619,Fast.src1620,Fast.src1621] : Bins) ++ ([Fast.src1622,Fast.src1623,Fast.src1624,Fast.src1625] : Bins)) ++ (([Fast.src1626,Fast.src1627,Fast.src1628,Fast.src1629] : Bins) ++ ([Fast.src1630,Fast.src1631,Fast.src1632,Fast.src1633] : Bins))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1618),(List.all_eq_true.mp one1622)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1626),(List.all_eq_true.mp one1630)⟩)⟩)
#print axioms verified1618
end Best
