import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1333 : Bins := [Fast.src1333,Fast.src1334,Fast.src1335,Fast.src1336,Fast.src1337,Fast.src1338,Fast.src1339,Fast.src1340,Fast.src1341,Fast.src1342,Fast.src1343,Fast.src1344,Fast.src1345,Fast.src1346,Fast.src1347,Fast.src1348,Fast.src1349,Fast.src1350,Fast.src1351,Fast.src1352,Fast.src1353,Fast.src1354,Fast.src1355,Fast.src1356,Fast.src1357,Fast.src1358,Fast.src1359,Fast.src1360,Fast.src1361,Fast.src1362,Fast.src1363,Fast.src1364,Fast.src1365,Fast.src1366,Fast.src1367,Fast.src1368,Fast.src1369,Fast.src1370,Fast.src1371,Fast.src1372,Fast.src1373,Fast.src1374,Fast.src1375,Fast.src1376,Fast.src1377,Fast.src1378,Fast.src1379,Fast.src1380]
theorem one1333 : ([Fast.src1333,Fast.src1334,Fast.src1335,Fast.src1336] : Bins).all (closed opts3) := by decide +kernel
theorem one1337 : ([Fast.src1337,Fast.src1338,Fast.src1339,Fast.src1340] : Bins).all (closed opts3) := by decide +kernel
theorem one1341 : ([Fast.src1341,Fast.src1342,Fast.src1343,Fast.src1344] : Bins).all (closed opts3) := by decide +kernel
theorem one1345 : ([Fast.src1345,Fast.src1346,Fast.src1347,Fast.src1348] : Bins).all (closed opts3) := by decide +kernel
theorem one1349 : ([Fast.src1349,Fast.src1350,Fast.src1351,Fast.src1352] : Bins).all (closed opts3) := by decide +kernel
theorem one1353 : ([Fast.src1353,Fast.src1354,Fast.src1355,Fast.src1356] : Bins).all (closed opts3) := by decide +kernel
theorem one1357 : ([Fast.src1357,Fast.src1358,Fast.src1359,Fast.src1360] : Bins).all (closed opts3) := by decide +kernel
theorem one1361 : ([Fast.src1361,Fast.src1362,Fast.src1363,Fast.src1364] : Bins).all (closed opts3) := by decide +kernel
theorem one1365 : ([Fast.src1365,Fast.src1366,Fast.src1367,Fast.src1368] : Bins).all (closed opts3) := by decide +kernel
theorem one1369 : ([Fast.src1369,Fast.src1370,Fast.src1371,Fast.src1372] : Bins).all (closed opts3) := by decide +kernel
theorem one1373 : ([Fast.src1373,Fast.src1374,Fast.src1375,Fast.src1376] : Bins).all (closed opts3) := by decide +kernel
theorem one1377 : ([Fast.src1377,Fast.src1378,Fast.src1379,Fast.src1380] : Bins).all (closed opts3) := by decide +kernel
theorem verified1333 : ∀ s ∈ pick1333, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1333,Fast.src1334,Fast.src1335,Fast.src1336] : Bins) ++ (([Fast.src1337,Fast.src1338,Fast.src1339,Fast.src1340] : Bins) ++ ([Fast.src1341,Fast.src1342,Fast.src1343,Fast.src1344] : Bins))) ++ (([Fast.src1345,Fast.src1346,Fast.src1347,Fast.src1348] : Bins) ++ (([Fast.src1349,Fast.src1350,Fast.src1351,Fast.src1352] : Bins) ++ ([Fast.src1353,Fast.src1354,Fast.src1355,Fast.src1356] : Bins)))) ++ ((([Fast.src1357,Fast.src1358,Fast.src1359,Fast.src1360] : Bins) ++ (([Fast.src1361,Fast.src1362,Fast.src1363,Fast.src1364] : Bins) ++ ([Fast.src1365,Fast.src1366,Fast.src1367,Fast.src1368] : Bins))) ++ (([Fast.src1369,Fast.src1370,Fast.src1371,Fast.src1372] : Bins) ++ (([Fast.src1373,Fast.src1374,Fast.src1375,Fast.src1376] : Bins) ++ ([Fast.src1377,Fast.src1378,Fast.src1379,Fast.src1380] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1333),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1337),(List.all_eq_true.mp one1341)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1345),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1349),(List.all_eq_true.mp one1353)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1357),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1361),(List.all_eq_true.mp one1365)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1369),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1373),(List.all_eq_true.mp one1377)⟩)⟩)⟩)⟩)
#print axioms verified1333
end Best
