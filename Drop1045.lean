import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick1045 : Bins := [Fast.src1045,Fast.src1046,Fast.src1047,Fast.src1048,Fast.src1049,Fast.src1050,Fast.src1051,Fast.src1052,Fast.src1053,Fast.src1054,Fast.src1055,Fast.src1056,Fast.src1057,Fast.src1058,Fast.src1059,Fast.src1060,Fast.src1061,Fast.src1062,Fast.src1063,Fast.src1064,Fast.src1065,Fast.src1066,Fast.src1067,Fast.src1068,Fast.src1069,Fast.src1070,Fast.src1071,Fast.src1072,Fast.src1073,Fast.src1074,Fast.src1075,Fast.src1076,Fast.src1077,Fast.src1078,Fast.src1079,Fast.src1080,Fast.src1081,Fast.src1082,Fast.src1083,Fast.src1084,Fast.src1085,Fast.src1086,Fast.src1087,Fast.src1088]
theorem one1045 : ([Fast.src1045,Fast.src1046,Fast.src1047,Fast.src1048] : Bins).all (closed opts3) := by decide +kernel
theorem one1049 : ([Fast.src1049,Fast.src1050,Fast.src1051,Fast.src1052] : Bins).all (closed opts3) := by decide +kernel
theorem one1053 : ([Fast.src1053,Fast.src1054,Fast.src1055,Fast.src1056] : Bins).all (closed opts3) := by decide +kernel
theorem one1057 : ([Fast.src1057,Fast.src1058,Fast.src1059,Fast.src1060] : Bins).all (closed opts3) := by decide +kernel
theorem one1061 : ([Fast.src1061,Fast.src1062,Fast.src1063,Fast.src1064] : Bins).all (closed opts3) := by decide +kernel
theorem one1065 : ([Fast.src1065,Fast.src1066,Fast.src1067,Fast.src1068] : Bins).all (closed opts3) := by decide +kernel
theorem one1069 : ([Fast.src1069,Fast.src1070,Fast.src1071,Fast.src1072] : Bins).all (closed opts3) := by decide +kernel
theorem one1073 : ([Fast.src1073,Fast.src1074,Fast.src1075,Fast.src1076] : Bins).all (closed opts3) := by decide +kernel
theorem one1077 : ([Fast.src1077,Fast.src1078,Fast.src1079,Fast.src1080] : Bins).all (closed opts3) := by decide +kernel
theorem one1081 : ([Fast.src1081,Fast.src1082,Fast.src1083,Fast.src1084] : Bins).all (closed opts3) := by decide +kernel
theorem one1085 : ([Fast.src1085,Fast.src1086,Fast.src1087,Fast.src1088] : Bins).all (closed opts3) := by decide +kernel
theorem verified1045 : ∀ s ∈ pick1045, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src1045,Fast.src1046,Fast.src1047,Fast.src1048] : Bins) ++ ([Fast.src1049,Fast.src1050,Fast.src1051,Fast.src1052] : Bins)) ++ (([Fast.src1053,Fast.src1054,Fast.src1055,Fast.src1056] : Bins) ++ (([Fast.src1057,Fast.src1058,Fast.src1059,Fast.src1060] : Bins) ++ ([Fast.src1061,Fast.src1062,Fast.src1063,Fast.src1064] : Bins)))) ++ ((([Fast.src1065,Fast.src1066,Fast.src1067,Fast.src1068] : Bins) ++ (([Fast.src1069,Fast.src1070,Fast.src1071,Fast.src1072] : Bins) ++ ([Fast.src1073,Fast.src1074,Fast.src1075,Fast.src1076] : Bins))) ++ (([Fast.src1077,Fast.src1078,Fast.src1079,Fast.src1080] : Bins) ++ (([Fast.src1081,Fast.src1082,Fast.src1083,Fast.src1084] : Bins) ++ ([Fast.src1085,Fast.src1086,Fast.src1087,Fast.src1088] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1045),(List.all_eq_true.mp one1049)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1053),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1057),(List.all_eq_true.mp one1061)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1065),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1069),(List.all_eq_true.mp one1073)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1077),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1081),(List.all_eq_true.mp one1085)⟩)⟩)⟩)⟩)
#print axioms verified1045
end Best
