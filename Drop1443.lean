import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1443 : Bins := [Fast.src1443,Fast.src1444,Fast.src1445,Fast.src1446,Fast.src1447,Fast.src1448,Fast.src1449,Fast.src1450,Fast.src1451,Fast.src1452,Fast.src1453,Fast.src1454,Fast.src1455,Fast.src1456,Fast.src1457,Fast.src1458,Fast.src1459,Fast.src1460,Fast.src1461,Fast.src1462,Fast.src1463,Fast.src1464,Fast.src1465,Fast.src1466,Fast.src1467,Fast.src1468,Fast.src1469,Fast.src1470,Fast.src1471,Fast.src1472,Fast.src1473,Fast.src1474,Fast.src1475,Fast.src1478,Fast.src1479]
theorem one1443 : ([Fast.src1443,Fast.src1444,Fast.src1445,Fast.src1446] : Bins).all (closed opts3) := by decide +kernel
theorem one1447 : ([Fast.src1447,Fast.src1448,Fast.src1449,Fast.src1450] : Bins).all (closed opts3) := by decide +kernel
theorem one1451 : ([Fast.src1451,Fast.src1452,Fast.src1453,Fast.src1454] : Bins).all (closed opts3) := by decide +kernel
theorem one1455 : ([Fast.src1455,Fast.src1456,Fast.src1457,Fast.src1458] : Bins).all (closed opts3) := by decide +kernel
theorem one1459 : ([Fast.src1459,Fast.src1460,Fast.src1461,Fast.src1462] : Bins).all (closed opts3) := by decide +kernel
theorem one1463 : ([Fast.src1463,Fast.src1464,Fast.src1465,Fast.src1466] : Bins).all (closed opts3) := by decide +kernel
theorem one1467 : ([Fast.src1467,Fast.src1468,Fast.src1469,Fast.src1470] : Bins).all (closed opts3) := by decide +kernel
theorem one1471 : ([Fast.src1471,Fast.src1472,Fast.src1473,Fast.src1474] : Bins).all (closed opts3) := by decide +kernel
theorem one1475 : ([Fast.src1475,Fast.src1478,Fast.src1479] : Bins).all (closed opts3) := by decide +kernel
theorem verified1443 : ∀ s ∈ pick1443, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1443,Fast.src1444,Fast.src1445,Fast.src1446] : Bins) ++ ([Fast.src1447,Fast.src1448,Fast.src1449,Fast.src1450] : Bins)) ++ (([Fast.src1451,Fast.src1452,Fast.src1453,Fast.src1454] : Bins) ++ ([Fast.src1455,Fast.src1456,Fast.src1457,Fast.src1458] : Bins))) ++ ((([Fast.src1459,Fast.src1460,Fast.src1461,Fast.src1462] : Bins) ++ ([Fast.src1463,Fast.src1464,Fast.src1465,Fast.src1466] : Bins)) ++ (([Fast.src1467,Fast.src1468,Fast.src1469,Fast.src1470] : Bins) ++ (([Fast.src1471,Fast.src1472,Fast.src1473,Fast.src1474] : Bins) ++ ([Fast.src1475,Fast.src1478,Fast.src1479] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1443),(List.all_eq_true.mp one1447)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1451),(List.all_eq_true.mp one1455)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1459),(List.all_eq_true.mp one1463)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1467),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1471),(List.all_eq_true.mp one1475)⟩)⟩)⟩)⟩)
#print axioms verified1443
end Best
