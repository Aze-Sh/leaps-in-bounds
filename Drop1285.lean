import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1285 : Bins := [Fast.src1285,Fast.src1286,Fast.src1287,Fast.src1288,Fast.src1289,Fast.src1290,Fast.src1291,Fast.src1292,Fast.src1293,Fast.src1294,Fast.src1295,Fast.src1296,Fast.src1297,Fast.src1298,Fast.src1299,Fast.src1300,Fast.src1301,Fast.src1302,Fast.src1303,Fast.src1304,Fast.src1305,Fast.src1306,Fast.src1307,Fast.src1308,Fast.src1309,Fast.src1310,Fast.src1311,Fast.src1312,Fast.src1313,Fast.src1314,Fast.src1315,Fast.src1316,Fast.src1317,Fast.src1318,Fast.src1319,Fast.src1320,Fast.src1321,Fast.src1322,Fast.src1323,Fast.src1324,Fast.src1325,Fast.src1326,Fast.src1327,Fast.src1328,Fast.src1329,Fast.src1330,Fast.src1331,Fast.src1332]
theorem one1285 : ([Fast.src1285,Fast.src1286,Fast.src1287,Fast.src1288] : Bins).all (closed opts3) := by decide +kernel
theorem one1289 : ([Fast.src1289,Fast.src1290,Fast.src1291,Fast.src1292] : Bins).all (closed opts3) := by decide +kernel
theorem one1293 : ([Fast.src1293,Fast.src1294,Fast.src1295,Fast.src1296] : Bins).all (closed opts3) := by decide +kernel
theorem one1297 : ([Fast.src1297,Fast.src1298,Fast.src1299,Fast.src1300] : Bins).all (closed opts3) := by decide +kernel
theorem one1301 : ([Fast.src1301,Fast.src1302,Fast.src1303,Fast.src1304] : Bins).all (closed opts3) := by decide +kernel
theorem one1305 : ([Fast.src1305,Fast.src1306,Fast.src1307,Fast.src1308] : Bins).all (closed opts3) := by decide +kernel
theorem one1309 : ([Fast.src1309,Fast.src1310,Fast.src1311,Fast.src1312] : Bins).all (closed opts3) := by decide +kernel
theorem one1313 : ([Fast.src1313,Fast.src1314,Fast.src1315,Fast.src1316] : Bins).all (closed opts3) := by decide +kernel
theorem one1317 : ([Fast.src1317,Fast.src1318,Fast.src1319,Fast.src1320] : Bins).all (closed opts3) := by decide +kernel
theorem one1321 : ([Fast.src1321,Fast.src1322,Fast.src1323,Fast.src1324] : Bins).all (closed opts3) := by decide +kernel
theorem one1325 : ([Fast.src1325,Fast.src1326,Fast.src1327,Fast.src1328] : Bins).all (closed opts3) := by decide +kernel
theorem one1329 : ([Fast.src1329,Fast.src1330,Fast.src1331,Fast.src1332] : Bins).all (closed opts3) := by decide +kernel
theorem verified1285 : ∀ s ∈ pick1285, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1285,Fast.src1286,Fast.src1287,Fast.src1288] : Bins) ++ (([Fast.src1289,Fast.src1290,Fast.src1291,Fast.src1292] : Bins) ++ ([Fast.src1293,Fast.src1294,Fast.src1295,Fast.src1296] : Bins))) ++ (([Fast.src1297,Fast.src1298,Fast.src1299,Fast.src1300] : Bins) ++ (([Fast.src1301,Fast.src1302,Fast.src1303,Fast.src1304] : Bins) ++ ([Fast.src1305,Fast.src1306,Fast.src1307,Fast.src1308] : Bins)))) ++ ((([Fast.src1309,Fast.src1310,Fast.src1311,Fast.src1312] : Bins) ++ (([Fast.src1313,Fast.src1314,Fast.src1315,Fast.src1316] : Bins) ++ ([Fast.src1317,Fast.src1318,Fast.src1319,Fast.src1320] : Bins))) ++ (([Fast.src1321,Fast.src1322,Fast.src1323,Fast.src1324] : Bins) ++ (([Fast.src1325,Fast.src1326,Fast.src1327,Fast.src1328] : Bins) ++ ([Fast.src1329,Fast.src1330,Fast.src1331,Fast.src1332] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1285),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1289),(List.all_eq_true.mp one1293)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1297),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1301),(List.all_eq_true.mp one1305)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1309),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1313),(List.all_eq_true.mp one1317)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1321),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1325),(List.all_eq_true.mp one1329)⟩)⟩)⟩)⟩)
#print axioms verified1285
end Best
