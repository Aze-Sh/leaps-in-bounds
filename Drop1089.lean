import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1089 : Bins := [Fast.src1089,Fast.src1090,Fast.src1091,Fast.src1092,Fast.src1093,Fast.src1094,Fast.src1095,Fast.src1096,Fast.src1097,Fast.src1098,Fast.src1099,Fast.src1100,Fast.src1101,Fast.src1102,Fast.src1103,Fast.src1104,Fast.src1105,Fast.src1106,Fast.src1107,Fast.src1108,Fast.src1109,Fast.src1110,Fast.src1111,Fast.src1112,Fast.src1113,Fast.src1114,Fast.src1115,Fast.src1116]
theorem one1089 : ([Fast.src1089,Fast.src1090,Fast.src1091,Fast.src1092] : Bins).all (closed opts3) := by decide +kernel
theorem one1093 : ([Fast.src1093,Fast.src1094,Fast.src1095,Fast.src1096] : Bins).all (closed opts3) := by decide +kernel
theorem one1097 : ([Fast.src1097,Fast.src1098,Fast.src1099,Fast.src1100] : Bins).all (closed opts3) := by decide +kernel
theorem one1101 : ([Fast.src1101,Fast.src1102,Fast.src1103,Fast.src1104] : Bins).all (closed opts3) := by decide +kernel
theorem one1105 : ([Fast.src1105,Fast.src1106,Fast.src1107,Fast.src1108] : Bins).all (closed opts3) := by decide +kernel
theorem one1109 : ([Fast.src1109,Fast.src1110,Fast.src1111,Fast.src1112] : Bins).all (closed opts3) := by decide +kernel
theorem one1113 : ([Fast.src1113,Fast.src1114,Fast.src1115,Fast.src1116] : Bins).all (closed opts3) := by decide +kernel
theorem verified1089 : ∀ s ∈ pick1089, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src1089,Fast.src1090,Fast.src1091,Fast.src1092] : Bins) ++ (([Fast.src1093,Fast.src1094,Fast.src1095,Fast.src1096] : Bins) ++ ([Fast.src1097,Fast.src1098,Fast.src1099,Fast.src1100] : Bins))) ++ ((([Fast.src1101,Fast.src1102,Fast.src1103,Fast.src1104] : Bins) ++ ([Fast.src1105,Fast.src1106,Fast.src1107,Fast.src1108] : Bins)) ++ (([Fast.src1109,Fast.src1110,Fast.src1111,Fast.src1112] : Bins) ++ ([Fast.src1113,Fast.src1114,Fast.src1115,Fast.src1116] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1089),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1093),(List.all_eq_true.mp one1097)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1101),(List.all_eq_true.mp one1105)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1109),(List.all_eq_true.mp one1113)⟩)⟩)⟩)
#print axioms verified1089
end Best
