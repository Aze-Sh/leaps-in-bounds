import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick913 : Bins := [Fast.src913,Fast.src914,Fast.src915,Fast.src916,Fast.src917,Fast.src918,Fast.src919,Fast.src920,Fast.src921,Fast.src922,Fast.src923,Fast.src924,Fast.src925,Fast.src926,Fast.src927,Fast.src928,Fast.src929,Fast.src930,Fast.src931,Fast.src932,Fast.src933,Fast.src934,Fast.src935,Fast.src936,Fast.src937,Fast.src938,Fast.src939,Fast.src940,Fast.src941,Fast.src942,Fast.src943,Fast.src944,Fast.src945,Fast.src946,Fast.src947,Fast.src948,Fast.src949,Fast.src950,Fast.src951,Fast.src952,Fast.src953,Fast.src954,Fast.src955,Fast.src956,Fast.src957,Fast.src958]
theorem one913 : ([Fast.src913,Fast.src914,Fast.src915,Fast.src916] : Bins).all (closed opts3) := by decide +kernel
theorem one917 : ([Fast.src917,Fast.src918,Fast.src919,Fast.src920] : Bins).all (closed opts3) := by decide +kernel
theorem one921 : ([Fast.src921,Fast.src922,Fast.src923,Fast.src924] : Bins).all (closed opts3) := by decide +kernel
theorem one925 : ([Fast.src925,Fast.src926,Fast.src927,Fast.src928] : Bins).all (closed opts3) := by decide +kernel
theorem one929 : ([Fast.src929,Fast.src930,Fast.src931,Fast.src932] : Bins).all (closed opts3) := by decide +kernel
theorem one933 : ([Fast.src933,Fast.src934,Fast.src935,Fast.src936] : Bins).all (closed opts3) := by decide +kernel
theorem one937 : ([Fast.src937,Fast.src938,Fast.src939,Fast.src940] : Bins).all (closed opts3) := by decide +kernel
theorem one941 : ([Fast.src941,Fast.src942,Fast.src943,Fast.src944] : Bins).all (closed opts3) := by decide +kernel
theorem one945 : ([Fast.src945,Fast.src946,Fast.src947,Fast.src948] : Bins).all (closed opts3) := by decide +kernel
theorem one949 : ([Fast.src949,Fast.src950,Fast.src951,Fast.src952] : Bins).all (closed opts3) := by decide +kernel
theorem one953 : ([Fast.src953,Fast.src954,Fast.src955,Fast.src956] : Bins).all (closed opts3) := by decide +kernel
theorem one957 : ([Fast.src957,Fast.src958] : Bins).all (closed opts3) := by decide +kernel
theorem verified913 : ∀ s ∈ pick913, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src913,Fast.src914,Fast.src915,Fast.src916] : Bins) ++ (([Fast.src917,Fast.src918,Fast.src919,Fast.src920] : Bins) ++ ([Fast.src921,Fast.src922,Fast.src923,Fast.src924] : Bins))) ++ (([Fast.src925,Fast.src926,Fast.src927,Fast.src928] : Bins) ++ (([Fast.src929,Fast.src930,Fast.src931,Fast.src932] : Bins) ++ ([Fast.src933,Fast.src934,Fast.src935,Fast.src936] : Bins)))) ++ ((([Fast.src937,Fast.src938,Fast.src939,Fast.src940] : Bins) ++ (([Fast.src941,Fast.src942,Fast.src943,Fast.src944] : Bins) ++ ([Fast.src945,Fast.src946,Fast.src947,Fast.src948] : Bins))) ++ (([Fast.src949,Fast.src950,Fast.src951,Fast.src952] : Bins) ++ (([Fast.src953,Fast.src954,Fast.src955,Fast.src956] : Bins) ++ ([Fast.src957,Fast.src958] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one913),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one917),(List.all_eq_true.mp one921)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one925),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one929),(List.all_eq_true.mp one933)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one937),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one941),(List.all_eq_true.mp one945)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one949),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one953),(List.all_eq_true.mp one957)⟩)⟩)⟩)⟩)
#print axioms verified913
end Best
