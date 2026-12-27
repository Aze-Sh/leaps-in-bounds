import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1202 : Bins := [Fast.src1202,Fast.src1203,Fast.src1204,Fast.src1205,Fast.src1206,Fast.src1207,Fast.src1208,Fast.src1209,Fast.src1210,Fast.src1211,Fast.src1212,Fast.src1213,Fast.src1214,Fast.src1215,Fast.src1216,Fast.src1217,Fast.src1218,Fast.src1219,Fast.src1220,Fast.src1221,Fast.src1222,Fast.src1223,Fast.src1224,Fast.src1225,Fast.src1226,Fast.src1227,Fast.src1228,Fast.src1229,Fast.src1230,Fast.src1231,Fast.src1232,Fast.src1233,Fast.src1234,Fast.src1235,Fast.src1236]
theorem one1202 : ([Fast.src1202,Fast.src1203,Fast.src1204,Fast.src1205] : Bins).all (closed opts3) := by decide +kernel
theorem one1206 : ([Fast.src1206,Fast.src1207,Fast.src1208,Fast.src1209] : Bins).all (closed opts3) := by decide +kernel
theorem one1210 : ([Fast.src1210,Fast.src1211,Fast.src1212,Fast.src1213] : Bins).all (closed opts3) := by decide +kernel
theorem one1214 : ([Fast.src1214,Fast.src1215,Fast.src1216,Fast.src1217] : Bins).all (closed opts3) := by decide +kernel
theorem one1218 : ([Fast.src1218,Fast.src1219,Fast.src1220,Fast.src1221] : Bins).all (closed opts3) := by decide +kernel
theorem one1222 : ([Fast.src1222,Fast.src1223,Fast.src1224,Fast.src1225] : Bins).all (closed opts3) := by decide +kernel
theorem one1226 : ([Fast.src1226,Fast.src1227,Fast.src1228,Fast.src1229] : Bins).all (closed opts3) := by decide +kernel
theorem one1230 : ([Fast.src1230,Fast.src1231,Fast.src1232,Fast.src1233] : Bins).all (closed opts3) := by decide +kernel
theorem one1234 : ([Fast.src1234,Fast.src1235,Fast.src1236] : Bins).all (closed opts3) := by decide +kernel
theorem verified1202 : ∀ s ∈ pick1202, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1202,Fast.src1203,Fast.src1204,Fast.src1205] : Bins) ++ ([Fast.src1206,Fast.src1207,Fast.src1208,Fast.src1209] : Bins)) ++ (([Fast.src1210,Fast.src1211,Fast.src1212,Fast.src1213] : Bins) ++ ([Fast.src1214,Fast.src1215,Fast.src1216,Fast.src1217] : Bins))) ++ ((([Fast.src1218,Fast.src1219,Fast.src1220,Fast.src1221] : Bins) ++ ([Fast.src1222,Fast.src1223,Fast.src1224,Fast.src1225] : Bins)) ++ (([Fast.src1226,Fast.src1227,Fast.src1228,Fast.src1229] : Bins) ++ (([Fast.src1230,Fast.src1231,Fast.src1232,Fast.src1233] : Bins) ++ ([Fast.src1234,Fast.src1235,Fast.src1236] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1202),(List.all_eq_true.mp one1206)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1210),(List.all_eq_true.mp one1214)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1218),(List.all_eq_true.mp one1222)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1226),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1230),(List.all_eq_true.mp one1234)⟩)⟩)⟩)⟩)
#print axioms verified1202
end Best
