import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1381 : Bins := [Fast.src1381,Fast.src1382,Fast.src1383,Fast.src1384,Fast.src1385,Fast.src1386,Fast.src1387,Fast.src1388,Fast.src1389,Fast.src1390,Fast.src1391,Fast.src1392,Fast.src1393,Fast.src1394,Fast.src1395,Fast.src1396,Fast.src1397,Fast.src1398,Fast.src1399,Fast.src1400,Fast.src1401,Fast.src1402,Fast.src1403,Fast.src1404,Fast.src1405,Fast.src1406,Fast.src1407,Fast.src1408,Fast.src1409,Fast.src1410,Fast.src1411,Fast.src1412,Fast.src1413,Fast.src1414,Fast.src1415,Fast.src1416,Fast.src1417,Fast.src1418,Fast.src1419,Fast.src1420,Fast.src1421,Fast.src1422,Fast.src1423,Fast.src1424,Fast.src1425,Fast.src1426,Fast.src1427,Fast.src1428]
theorem one1381 : ([Fast.src1381,Fast.src1382,Fast.src1383,Fast.src1384] : Bins).all (closed opts3) := by decide +kernel
theorem one1385 : ([Fast.src1385,Fast.src1386,Fast.src1387,Fast.src1388] : Bins).all (closed opts3) := by decide +kernel
theorem one1389 : ([Fast.src1389,Fast.src1390,Fast.src1391,Fast.src1392] : Bins).all (closed opts3) := by decide +kernel
theorem one1393 : ([Fast.src1393,Fast.src1394,Fast.src1395,Fast.src1396] : Bins).all (closed opts3) := by decide +kernel
theorem one1397 : ([Fast.src1397,Fast.src1398,Fast.src1399,Fast.src1400] : Bins).all (closed opts3) := by decide +kernel
theorem one1401 : ([Fast.src1401,Fast.src1402,Fast.src1403,Fast.src1404] : Bins).all (closed opts3) := by decide +kernel
theorem one1405 : ([Fast.src1405,Fast.src1406,Fast.src1407,Fast.src1408] : Bins).all (closed opts3) := by decide +kernel
theorem one1409 : ([Fast.src1409,Fast.src1410,Fast.src1411,Fast.src1412] : Bins).all (closed opts3) := by decide +kernel
theorem one1413 : ([Fast.src1413,Fast.src1414,Fast.src1415,Fast.src1416] : Bins).all (closed opts3) := by decide +kernel
theorem one1417 : ([Fast.src1417,Fast.src1418,Fast.src1419,Fast.src1420] : Bins).all (closed opts3) := by decide +kernel
theorem one1421 : ([Fast.src1421,Fast.src1422,Fast.src1423,Fast.src1424] : Bins).all (closed opts3) := by decide +kernel
theorem one1425 : ([Fast.src1425,Fast.src1426,Fast.src1427,Fast.src1428] : Bins).all (closed opts3) := by decide +kernel
theorem verified1381 : ∀ s ∈ pick1381, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1381,Fast.src1382,Fast.src1383,Fast.src1384] : Bins) ++ (([Fast.src1385,Fast.src1386,Fast.src1387,Fast.src1388] : Bins) ++ ([Fast.src1389,Fast.src1390,Fast.src1391,Fast.src1392] : Bins))) ++ (([Fast.src1393,Fast.src1394,Fast.src1395,Fast.src1396] : Bins) ++ (([Fast.src1397,Fast.src1398,Fast.src1399,Fast.src1400] : Bins) ++ ([Fast.src1401,Fast.src1402,Fast.src1403,Fast.src1404] : Bins)))) ++ ((([Fast.src1405,Fast.src1406,Fast.src1407,Fast.src1408] : Bins) ++ (([Fast.src1409,Fast.src1410,Fast.src1411,Fast.src1412] : Bins) ++ ([Fast.src1413,Fast.src1414,Fast.src1415,Fast.src1416] : Bins))) ++ (([Fast.src1417,Fast.src1418,Fast.src1419,Fast.src1420] : Bins) ++ (([Fast.src1421,Fast.src1422,Fast.src1423,Fast.src1424] : Bins) ++ ([Fast.src1425,Fast.src1426,Fast.src1427,Fast.src1428] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1381),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1385),(List.all_eq_true.mp one1389)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1393),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1397),(List.all_eq_true.mp one1401)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1405),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1409),(List.all_eq_true.mp one1413)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1417),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1421),(List.all_eq_true.mp one1425)⟩)⟩)⟩)⟩)
#print axioms verified1381
end Best
