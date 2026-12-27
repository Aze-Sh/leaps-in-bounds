import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1506 : Bins := [Fast.src1506,Fast.src1507,Fast.src1508,Fast.src1509,Fast.src1510,Fast.src1511,Fast.src1512,Fast.src1513,Fast.src1514,Fast.src1515,Fast.src1516,Fast.src1517,Fast.src1518,Fast.src1519,Fast.src1520,Fast.src1521,Fast.src1522,Fast.src1523,Fast.src1524,Fast.src1525,Fast.src1526]
theorem one1506 : ([Fast.src1506,Fast.src1507,Fast.src1508,Fast.src1509] : Bins).all (closed opts3) := by decide +kernel
theorem one1510 : ([Fast.src1510,Fast.src1511,Fast.src1512,Fast.src1513] : Bins).all (closed opts3) := by decide +kernel
theorem one1514 : ([Fast.src1514,Fast.src1515,Fast.src1516,Fast.src1517] : Bins).all (closed opts3) := by decide +kernel
theorem one1518 : ([Fast.src1518,Fast.src1519,Fast.src1520,Fast.src1521] : Bins).all (closed opts3) := by decide +kernel
theorem one1522 : ([Fast.src1522,Fast.src1523,Fast.src1524,Fast.src1525] : Bins).all (closed opts3) := by decide +kernel
theorem one1526 : ([Fast.src1526] : Bins).all (closed opts3) := by decide +kernel
theorem verified1506 : ∀ s ∈ pick1506, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1506,Fast.src1507,Fast.src1508,Fast.src1509] : Bins) ++ (([Fast.src1510,Fast.src1511,Fast.src1512,Fast.src1513] : Bins) ++ ([Fast.src1514,Fast.src1515,Fast.src1516,Fast.src1517] : Bins))) ++ (([Fast.src1518,Fast.src1519,Fast.src1520,Fast.src1521] : Bins) ++ (([Fast.src1522,Fast.src1523,Fast.src1524,Fast.src1525] : Bins) ++ ([Fast.src1526] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1506),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1510),(List.all_eq_true.mp one1514)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1518),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1522),(List.all_eq_true.mp one1526)⟩)⟩)⟩)
#print axioms verified1506
end Best
