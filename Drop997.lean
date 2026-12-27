import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick997 : Bins := [Fast.src997,Fast.src998,Fast.src999,Fast.src1000,Fast.src1001,Fast.src1002,Fast.src1003,Fast.src1004,Fast.src1005,Fast.src1006,Fast.src1007,Fast.src1008,Fast.src1009,Fast.src1010,Fast.src1011,Fast.src1012,Fast.src1013,Fast.src1014,Fast.src1015,Fast.src1016,Fast.src1017,Fast.src1018,Fast.src1019,Fast.src1020,Fast.src1021,Fast.src1022,Fast.src1023,Fast.src1024,Fast.src1025,Fast.src1026,Fast.src1027,Fast.src1028,Fast.src1029,Fast.src1030,Fast.src1031,Fast.src1032,Fast.src1033,Fast.src1034,Fast.src1035,Fast.src1036,Fast.src1037,Fast.src1038,Fast.src1039,Fast.src1040,Fast.src1041,Fast.src1042,Fast.src1043,Fast.src1044]
theorem one997 : ([Fast.src997,Fast.src998,Fast.src999,Fast.src1000] : Bins).all (closed opts3) := by decide +kernel
theorem one1001 : ([Fast.src1001,Fast.src1002,Fast.src1003,Fast.src1004] : Bins).all (closed opts3) := by decide +kernel
theorem one1005 : ([Fast.src1005,Fast.src1006,Fast.src1007,Fast.src1008] : Bins).all (closed opts3) := by decide +kernel
theorem one1009 : ([Fast.src1009,Fast.src1010,Fast.src1011,Fast.src1012] : Bins).all (closed opts3) := by decide +kernel
theorem one1013 : ([Fast.src1013,Fast.src1014,Fast.src1015,Fast.src1016] : Bins).all (closed opts3) := by decide +kernel
theorem one1017 : ([Fast.src1017,Fast.src1018,Fast.src1019,Fast.src1020] : Bins).all (closed opts3) := by decide +kernel
theorem one1021 : ([Fast.src1021,Fast.src1022,Fast.src1023,Fast.src1024] : Bins).all (closed opts3) := by decide +kernel
theorem one1025 : ([Fast.src1025,Fast.src1026,Fast.src1027,Fast.src1028] : Bins).all (closed opts3) := by decide +kernel
theorem one1029 : ([Fast.src1029,Fast.src1030,Fast.src1031,Fast.src1032] : Bins).all (closed opts3) := by decide +kernel
theorem one1033 : ([Fast.src1033,Fast.src1034,Fast.src1035,Fast.src1036] : Bins).all (closed opts3) := by decide +kernel
theorem one1037 : ([Fast.src1037,Fast.src1038,Fast.src1039,Fast.src1040] : Bins).all (closed opts3) := by decide +kernel
theorem one1041 : ([Fast.src1041,Fast.src1042,Fast.src1043,Fast.src1044] : Bins).all (closed opts3) := by decide +kernel
theorem verified997 : ∀ s ∈ pick997, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src997,Fast.src998,Fast.src999,Fast.src1000] : Bins) ++ (([Fast.src1001,Fast.src1002,Fast.src1003,Fast.src1004] : Bins) ++ ([Fast.src1005,Fast.src1006,Fast.src1007,Fast.src1008] : Bins))) ++ (([Fast.src1009,Fast.src1010,Fast.src1011,Fast.src1012] : Bins) ++ (([Fast.src1013,Fast.src1014,Fast.src1015,Fast.src1016] : Bins) ++ ([Fast.src1017,Fast.src1018,Fast.src1019,Fast.src1020] : Bins)))) ++ ((([Fast.src1021,Fast.src1022,Fast.src1023,Fast.src1024] : Bins) ++ (([Fast.src1025,Fast.src1026,Fast.src1027,Fast.src1028] : Bins) ++ ([Fast.src1029,Fast.src1030,Fast.src1031,Fast.src1032] : Bins))) ++ (([Fast.src1033,Fast.src1034,Fast.src1035,Fast.src1036] : Bins) ++ (([Fast.src1037,Fast.src1038,Fast.src1039,Fast.src1040] : Bins) ++ ([Fast.src1041,Fast.src1042,Fast.src1043,Fast.src1044] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one997),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1001),(List.all_eq_true.mp one1005)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1009),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1013),(List.all_eq_true.mp one1017)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1021),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1025),(List.all_eq_true.mp one1029)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1033),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one1037),(List.all_eq_true.mp one1041)⟩)⟩)⟩)⟩)
#print axioms verified997
end Best
