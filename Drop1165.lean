import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1165 : Bins := [Fast.src1165,Fast.src1166,Fast.src1167,Fast.src1168,Fast.src1169,Fast.src1170,Fast.src1171,Fast.src1172,Fast.src1173,Fast.src1174,Fast.src1175,Fast.src1176,Fast.src1177,Fast.src1178,Fast.src1179,Fast.src1180,Fast.src1181,Fast.src1182,Fast.src1183,Fast.src1184,Fast.src1185,Fast.src1186,Fast.src1187,Fast.src1188,Fast.src1189,Fast.src1190,Fast.src1191,Fast.src1192,Fast.src1193,Fast.src1194,Fast.src1195,Fast.src1196,Fast.src1197,Fast.src1198,Fast.src1199,Fast.src1200,Fast.src1201]
theorem one1165 : ([Fast.src1165,Fast.src1166,Fast.src1167,Fast.src1168] : Bins).all (closed opts3) := by decide +kernel
theorem one1169 : ([Fast.src1169,Fast.src1170,Fast.src1171,Fast.src1172] : Bins).all (closed opts3) := by decide +kernel
theorem one1173 : ([Fast.src1173,Fast.src1174,Fast.src1175,Fast.src1176] : Bins).all (closed opts3) := by decide +kernel
theorem one1177 : ([Fast.src1177,Fast.src1178,Fast.src1179,Fast.src1180] : Bins).all (closed opts3) := by decide +kernel
theorem one1181 : ([Fast.src1181,Fast.src1182,Fast.src1183,Fast.src1184] : Bins).all (closed opts3) := by decide +kernel
theorem one1185 : ([Fast.src1185,Fast.src1186,Fast.src1187,Fast.src1188] : Bins).all (closed opts3) := by decide +kernel
theorem one1189 : ([Fast.src1189,Fast.src1190,Fast.src1191,Fast.src1192] : Bins).all (closed opts3) := by decide +kernel
theorem one1193 : ([Fast.src1193,Fast.src1194,Fast.src1195,Fast.src1196] : Bins).all (closed opts3) := by decide +kernel
theorem one1197 : ([Fast.src1197,Fast.src1198,Fast.src1199,Fast.src1200] : Bins).all (closed opts3) := by decide +kernel
theorem one1201 : ([Fast.src1201] : Bins).all (closed opts3) := by decide +kernel
theorem verified1165 : ∀ s ∈ pick1165, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1165,Fast.src1166,Fast.src1167,Fast.src1168] : Bins) ++ ([Fast.src1169,Fast.src1170,Fast.src1171,Fast.src1172] : Bins)) ++ (([Fast.src1173,Fast.src1174,Fast.src1175,Fast.src1176] : Bins) ++ (([Fast.src1177,Fast.src1178,Fast.src1179,Fast.src1180] : Bins) ++ ([Fast.src1181,Fast.src1182,Fast.src1183,Fast.src1184] : Bins)))) ++ ((([Fast.src1185,Fast.src1186,Fast.src1187,Fast.src1188] : Bins) ++ ([Fast.src1189,Fast.src1190,Fast.src1191,Fast.src1192] : Bins)) ++ (([Fast.src1193,Fast.src1194,Fast.src1195,Fast.src1196] : Bins) ++ (([Fast.src1197,Fast.src1198,Fast.src1199,Fast.src1200] : Bins) ++ ([Fast.src1201] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1165),(List.all_eq_true.mp one1169)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1173),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1177),(List.all_eq_true.mp one1181)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1185),(List.all_eq_true.mp one1189)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1193),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1197),(List.all_eq_true.mp one1201)⟩)⟩)⟩)⟩)
#print axioms verified1165
end Best
