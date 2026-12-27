import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1237 : Bins := [Fast.src1237,Fast.src1238,Fast.src1239,Fast.src1240,Fast.src1241,Fast.src1242,Fast.src1243,Fast.src1244,Fast.src1245,Fast.src1246,Fast.src1247,Fast.src1248,Fast.src1249,Fast.src1250,Fast.src1251,Fast.src1252,Fast.src1253,Fast.src1254,Fast.src1255,Fast.src1256,Fast.src1257,Fast.src1258,Fast.src1259,Fast.src1260,Fast.src1261,Fast.src1262,Fast.src1263,Fast.src1264,Fast.src1265,Fast.src1266,Fast.src1267,Fast.src1268,Fast.src1269,Fast.src1270,Fast.src1271,Fast.src1272,Fast.src1273,Fast.src1274,Fast.src1275,Fast.src1276,Fast.src1277,Fast.src1278,Fast.src1279,Fast.src1280,Fast.src1281,Fast.src1282,Fast.src1283,Fast.src1284]
theorem one1237 : ([Fast.src1237,Fast.src1238,Fast.src1239,Fast.src1240] : Bins).all (closed opts3) := by decide +kernel
theorem one1241 : ([Fast.src1241,Fast.src1242,Fast.src1243,Fast.src1244] : Bins).all (closed opts3) := by decide +kernel
theorem one1245 : ([Fast.src1245,Fast.src1246,Fast.src1247,Fast.src1248] : Bins).all (closed opts3) := by decide +kernel
theorem one1249 : ([Fast.src1249,Fast.src1250,Fast.src1251,Fast.src1252] : Bins).all (closed opts3) := by decide +kernel
theorem one1253 : ([Fast.src1253,Fast.src1254,Fast.src1255,Fast.src1256] : Bins).all (closed opts3) := by decide +kernel
theorem one1257 : ([Fast.src1257,Fast.src1258,Fast.src1259,Fast.src1260] : Bins).all (closed opts3) := by decide +kernel
theorem one1261 : ([Fast.src1261,Fast.src1262,Fast.src1263,Fast.src1264] : Bins).all (closed opts3) := by decide +kernel
theorem one1265 : ([Fast.src1265,Fast.src1266,Fast.src1267,Fast.src1268] : Bins).all (closed opts3) := by decide +kernel
theorem one1269 : ([Fast.src1269,Fast.src1270,Fast.src1271,Fast.src1272] : Bins).all (closed opts3) := by decide +kernel
theorem one1273 : ([Fast.src1273,Fast.src1274,Fast.src1275,Fast.src1276] : Bins).all (closed opts3) := by decide +kernel
theorem one1277 : ([Fast.src1277,Fast.src1278,Fast.src1279,Fast.src1280] : Bins).all (closed opts3) := by decide +kernel
theorem one1281 : ([Fast.src1281,Fast.src1282,Fast.src1283,Fast.src1284] : Bins).all (closed opts3) := by decide +kernel
theorem verified1237 : ∀ s ∈ pick1237, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1237,Fast.src1238,Fast.src1239,Fast.src1240] : Bins) ++ (([Fast.src1241,Fast.src1242,Fast.src1243,Fast.src1244] : Bins) ++ ([Fast.src1245,Fast.src1246,Fast.src1247,Fast.src1248] : Bins))) ++ (([Fast.src1249,Fast.src1250,Fast.src1251,Fast.src1252] : Bins) ++ (([Fast.src1253,Fast.src1254,Fast.src1255,Fast.src1256] : Bins) ++ ([Fast.src1257,Fast.src1258,Fast.src1259,Fast.src1260] : Bins)))) ++ ((([Fast.src1261,Fast.src1262,Fast.src1263,Fast.src1264] : Bins) ++ (([Fast.src1265,Fast.src1266,Fast.src1267,Fast.src1268] : Bins) ++ ([Fast.src1269,Fast.src1270,Fast.src1271,Fast.src1272] : Bins))) ++ (([Fast.src1273,Fast.src1274,Fast.src1275,Fast.src1276] : Bins) ++ (([Fast.src1277,Fast.src1278,Fast.src1279,Fast.src1280] : Bins) ++ ([Fast.src1281,Fast.src1282,Fast.src1283,Fast.src1284] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1237),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1241),(List.all_eq_true.mp one1245)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1249),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1253),(List.all_eq_true.mp one1257)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1261),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1265),(List.all_eq_true.mp one1269)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1273),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1277),(List.all_eq_true.mp one1281)⟩)⟩)⟩)⟩)
#print axioms verified1237
end Best
