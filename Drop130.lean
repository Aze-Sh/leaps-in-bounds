import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick130 : Bins := [Fast.src130,Fast.src131,Fast.src132,Fast.src133,Fast.src134,Fast.src135,Fast.src136,Fast.src137,Fast.src138,Fast.src139,Fast.src140,Fast.src141,Fast.src142,Fast.src143,Fast.src144,Fast.src145,Fast.src146,Fast.src147,Fast.src148,Fast.src149,Fast.src150,Fast.src151,Fast.src152,Fast.src153,Fast.src154,Fast.src155,Fast.src156,Fast.src157,Fast.src158,Fast.src159,Fast.src160,Fast.src161,Fast.src162,Fast.src163,Fast.src164,Fast.src165,Fast.src166,Fast.src167,Fast.src168,Fast.src169,Fast.src170,Fast.src171,Fast.src172,Fast.src173,Fast.src174,Fast.src175]
theorem one130 : ([Fast.src130,Fast.src131,Fast.src132,Fast.src133] : Bins).all (closed opts3) := by decide +kernel
theorem one134 : ([Fast.src134,Fast.src135,Fast.src136,Fast.src137] : Bins).all (closed opts3) := by decide +kernel
theorem one138 : ([Fast.src138,Fast.src139,Fast.src140,Fast.src141] : Bins).all (closed opts3) := by decide +kernel
theorem one142 : ([Fast.src142,Fast.src143,Fast.src144,Fast.src145] : Bins).all (closed opts3) := by decide +kernel
theorem one146 : ([Fast.src146,Fast.src147,Fast.src148,Fast.src149] : Bins).all (closed opts3) := by decide +kernel
theorem one150 : ([Fast.src150,Fast.src151,Fast.src152,Fast.src153] : Bins).all (closed opts3) := by decide +kernel
theorem one154 : ([Fast.src154,Fast.src155,Fast.src156,Fast.src157] : Bins).all (closed opts3) := by decide +kernel
theorem one158 : ([Fast.src158,Fast.src159,Fast.src160,Fast.src161] : Bins).all (closed opts3) := by decide +kernel
theorem one162 : ([Fast.src162,Fast.src163,Fast.src164,Fast.src165] : Bins).all (closed opts3) := by decide +kernel
theorem one166 : ([Fast.src166,Fast.src167,Fast.src168,Fast.src169] : Bins).all (closed opts3) := by decide +kernel
theorem one170 : ([Fast.src170,Fast.src171,Fast.src172,Fast.src173] : Bins).all (closed opts3) := by decide +kernel
theorem one174 : ([Fast.src174,Fast.src175] : Bins).all (closed opts3) := by decide +kernel
theorem verified130 : ∀ s ∈ pick130, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src130,Fast.src131,Fast.src132,Fast.src133] : Bins) ++ (([Fast.src134,Fast.src135,Fast.src136,Fast.src137] : Bins) ++ ([Fast.src138,Fast.src139,Fast.src140,Fast.src141] : Bins))) ++ (([Fast.src142,Fast.src143,Fast.src144,Fast.src145] : Bins) ++ (([Fast.src146,Fast.src147,Fast.src148,Fast.src149] : Bins) ++ ([Fast.src150,Fast.src151,Fast.src152,Fast.src153] : Bins)))) ++ ((([Fast.src154,Fast.src155,Fast.src156,Fast.src157] : Bins) ++ (([Fast.src158,Fast.src159,Fast.src160,Fast.src161] : Bins) ++ ([Fast.src162,Fast.src163,Fast.src164,Fast.src165] : Bins))) ++ (([Fast.src166,Fast.src167,Fast.src168,Fast.src169] : Bins) ++ (([Fast.src170,Fast.src171,Fast.src172,Fast.src173] : Bins) ++ ([Fast.src174,Fast.src175] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one130),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one134),(List.all_eq_true.mp one138)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one142),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one146),(List.all_eq_true.mp one150)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one154),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one158),(List.all_eq_true.mp one162)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one166),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one170),(List.all_eq_true.mp one174)⟩)⟩)⟩)⟩)
#print axioms verified130
end Best
