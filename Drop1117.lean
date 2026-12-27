import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1117 : Bins := [Fast.src1117,Fast.src1118,Fast.src1119,Fast.src1120,Fast.src1121,Fast.src1122,Fast.src1123,Fast.src1124,Fast.src1125,Fast.src1126,Fast.src1127,Fast.src1128,Fast.src1129,Fast.src1130,Fast.src1131,Fast.src1132,Fast.src1133,Fast.src1134,Fast.src1135,Fast.src1136,Fast.src1137,Fast.src1138,Fast.src1139,Fast.src1140,Fast.src1141,Fast.src1142,Fast.src1143,Fast.src1144,Fast.src1145,Fast.src1146,Fast.src1147,Fast.src1148,Fast.src1149,Fast.src1150,Fast.src1151,Fast.src1152,Fast.src1153,Fast.src1154,Fast.src1155,Fast.src1156,Fast.src1157,Fast.src1158,Fast.src1159,Fast.src1160,Fast.src1161,Fast.src1162,Fast.src1163,Fast.src1164]
theorem one1117 : ([Fast.src1117,Fast.src1118,Fast.src1119,Fast.src1120] : Bins).all (closed opts3) := by decide +kernel
theorem one1121 : ([Fast.src1121,Fast.src1122,Fast.src1123,Fast.src1124] : Bins).all (closed opts3) := by decide +kernel
theorem one1125 : ([Fast.src1125,Fast.src1126,Fast.src1127,Fast.src1128] : Bins).all (closed opts3) := by decide +kernel
theorem one1129 : ([Fast.src1129,Fast.src1130,Fast.src1131,Fast.src1132] : Bins).all (closed opts3) := by decide +kernel
theorem one1133 : ([Fast.src1133,Fast.src1134,Fast.src1135,Fast.src1136] : Bins).all (closed opts3) := by decide +kernel
theorem one1137 : ([Fast.src1137,Fast.src1138,Fast.src1139,Fast.src1140] : Bins).all (closed opts3) := by decide +kernel
theorem one1141 : ([Fast.src1141,Fast.src1142,Fast.src1143,Fast.src1144] : Bins).all (closed opts3) := by decide +kernel
theorem one1145 : ([Fast.src1145,Fast.src1146,Fast.src1147,Fast.src1148] : Bins).all (closed opts3) := by decide +kernel
theorem one1149 : ([Fast.src1149,Fast.src1150,Fast.src1151,Fast.src1152] : Bins).all (closed opts3) := by decide +kernel
theorem one1153 : ([Fast.src1153,Fast.src1154,Fast.src1155,Fast.src1156] : Bins).all (closed opts3) := by decide +kernel
theorem one1157 : ([Fast.src1157,Fast.src1158,Fast.src1159,Fast.src1160] : Bins).all (closed opts3) := by decide +kernel
theorem one1161 : ([Fast.src1161,Fast.src1162,Fast.src1163,Fast.src1164] : Bins).all (closed opts3) := by decide +kernel
theorem verified1117 : ∀ s ∈ pick1117, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1117,Fast.src1118,Fast.src1119,Fast.src1120] : Bins) ++ (([Fast.src1121,Fast.src1122,Fast.src1123,Fast.src1124] : Bins) ++ ([Fast.src1125,Fast.src1126,Fast.src1127,Fast.src1128] : Bins))) ++ (([Fast.src1129,Fast.src1130,Fast.src1131,Fast.src1132] : Bins) ++ (([Fast.src1133,Fast.src1134,Fast.src1135,Fast.src1136] : Bins) ++ ([Fast.src1137,Fast.src1138,Fast.src1139,Fast.src1140] : Bins)))) ++ ((([Fast.src1141,Fast.src1142,Fast.src1143,Fast.src1144] : Bins) ++ (([Fast.src1145,Fast.src1146,Fast.src1147,Fast.src1148] : Bins) ++ ([Fast.src1149,Fast.src1150,Fast.src1151,Fast.src1152] : Bins))) ++ (([Fast.src1153,Fast.src1154,Fast.src1155,Fast.src1156] : Bins) ++ (([Fast.src1157,Fast.src1158,Fast.src1159,Fast.src1160] : Bins) ++ ([Fast.src1161,Fast.src1162,Fast.src1163,Fast.src1164] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1117),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1121),(List.all_eq_true.mp one1125)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1129),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1133),(List.all_eq_true.mp one1137)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1141),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1145),(List.all_eq_true.mp one1149)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1153),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1157),(List.all_eq_true.mp one1161)⟩)⟩)⟩)⟩)
#print axioms verified1117
end Best
