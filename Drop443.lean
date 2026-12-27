import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick443 : Bins := [Fast.src443,Fast.src444,Fast.src445,Fast.src446,Fast.src447,Fast.src448,Fast.src449,Fast.src450,Fast.src451,Fast.src452,Fast.src453,Fast.src454,Fast.src455,Fast.src456,Fast.src457,Fast.src458,Fast.src459,Fast.src460,Fast.src461,Fast.src462,Fast.src463,Fast.src464,Fast.src465,Fast.src466,Fast.src467,Fast.src468,Fast.src469,Fast.src470,Fast.src471,Fast.src472,Fast.src473,Fast.src474,Fast.src475,Fast.src476,Fast.src477,Fast.src478,Fast.src479,Fast.src480,Fast.src481,Fast.src482,Fast.src483,Fast.src484,Fast.src485,Fast.src486,Fast.src487,Fast.src488,Fast.src489,Fast.src490]
theorem one443 : ([Fast.src443,Fast.src444,Fast.src445,Fast.src446] : Bins).all (closed opts3) := by decide +kernel
theorem one447 : ([Fast.src447,Fast.src448,Fast.src449,Fast.src450] : Bins).all (closed opts3) := by decide +kernel
theorem one451 : ([Fast.src451,Fast.src452,Fast.src453,Fast.src454] : Bins).all (closed opts3) := by decide +kernel
theorem one455 : ([Fast.src455,Fast.src456,Fast.src457,Fast.src458] : Bins).all (closed opts3) := by decide +kernel
theorem one459 : ([Fast.src459,Fast.src460,Fast.src461,Fast.src462] : Bins).all (closed opts3) := by decide +kernel
theorem one463 : ([Fast.src463,Fast.src464,Fast.src465,Fast.src466] : Bins).all (closed opts3) := by decide +kernel
theorem one467 : ([Fast.src467,Fast.src468,Fast.src469,Fast.src470] : Bins).all (closed opts3) := by decide +kernel
theorem one471 : ([Fast.src471,Fast.src472,Fast.src473,Fast.src474] : Bins).all (closed opts3) := by decide +kernel
theorem one475 : ([Fast.src475,Fast.src476,Fast.src477,Fast.src478] : Bins).all (closed opts3) := by decide +kernel
theorem one479 : ([Fast.src479,Fast.src480,Fast.src481,Fast.src482] : Bins).all (closed opts3) := by decide +kernel
theorem one483 : ([Fast.src483,Fast.src484,Fast.src485,Fast.src486] : Bins).all (closed opts3) := by decide +kernel
theorem one487 : ([Fast.src487,Fast.src488,Fast.src489,Fast.src490] : Bins).all (closed opts3) := by decide +kernel
theorem verified443 : ∀ s ∈ pick443, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src443,Fast.src444,Fast.src445,Fast.src446] : Bins) ++ (([Fast.src447,Fast.src448,Fast.src449,Fast.src450] : Bins) ++ ([Fast.src451,Fast.src452,Fast.src453,Fast.src454] : Bins))) ++ (([Fast.src455,Fast.src456,Fast.src457,Fast.src458] : Bins) ++ (([Fast.src459,Fast.src460,Fast.src461,Fast.src462] : Bins) ++ ([Fast.src463,Fast.src464,Fast.src465,Fast.src466] : Bins)))) ++ ((([Fast.src467,Fast.src468,Fast.src469,Fast.src470] : Bins) ++ (([Fast.src471,Fast.src472,Fast.src473,Fast.src474] : Bins) ++ ([Fast.src475,Fast.src476,Fast.src477,Fast.src478] : Bins))) ++ (([Fast.src479,Fast.src480,Fast.src481,Fast.src482] : Bins) ++ (([Fast.src483,Fast.src484,Fast.src485,Fast.src486] : Bins) ++ ([Fast.src487,Fast.src488,Fast.src489,Fast.src490] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one443),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one447),(List.all_eq_true.mp one451)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one455),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one459),(List.all_eq_true.mp one463)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one467),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one471),(List.all_eq_true.mp one475)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one479),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one483),(List.all_eq_true.mp one487)⟩)⟩)⟩)⟩)
#print axioms verified443
end Best
