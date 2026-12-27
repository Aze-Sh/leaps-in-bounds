import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick727 : Bins := [Fast.src727,Fast.src728,Fast.src729,Fast.src730,Fast.src731,Fast.src732,Fast.src733,Fast.src734,Fast.src735,Fast.src736,Fast.src737,Fast.src738,Fast.src739,Fast.src740,Fast.src741,Fast.src742,Fast.src743,Fast.src744,Fast.src745,Fast.src746,Fast.src747,Fast.src748,Fast.src749,Fast.src750,Fast.src751,Fast.src752,Fast.src753,Fast.src754,Fast.src755,Fast.src756,Fast.src757,Fast.src758,Fast.src759,Fast.src760,Fast.src761,Fast.src762,Fast.src763,Fast.src764,Fast.src765,Fast.src766,Fast.src767,Fast.src768]
theorem one727 : ([Fast.src727,Fast.src728,Fast.src729,Fast.src730] : Bins).all (closed opts3) := by decide +kernel
theorem one731 : ([Fast.src731,Fast.src732,Fast.src733,Fast.src734] : Bins).all (closed opts3) := by decide +kernel
theorem one735 : ([Fast.src735,Fast.src736,Fast.src737,Fast.src738] : Bins).all (closed opts3) := by decide +kernel
theorem one739 : ([Fast.src739,Fast.src740,Fast.src741,Fast.src742] : Bins).all (closed opts3) := by decide +kernel
theorem one743 : ([Fast.src743,Fast.src744,Fast.src745,Fast.src746] : Bins).all (closed opts3) := by decide +kernel
theorem one747 : ([Fast.src747,Fast.src748,Fast.src749,Fast.src750] : Bins).all (closed opts3) := by decide +kernel
theorem one751 : ([Fast.src751,Fast.src752,Fast.src753,Fast.src754] : Bins).all (closed opts3) := by decide +kernel
theorem one755 : ([Fast.src755,Fast.src756,Fast.src757,Fast.src758] : Bins).all (closed opts3) := by decide +kernel
theorem one759 : ([Fast.src759,Fast.src760,Fast.src761,Fast.src762] : Bins).all (closed opts3) := by decide +kernel
theorem one763 : ([Fast.src763,Fast.src764,Fast.src765,Fast.src766] : Bins).all (closed opts3) := by decide +kernel
theorem one767 : ([Fast.src767,Fast.src768] : Bins).all (closed opts3) := by decide +kernel
theorem verified727 : ∀ s ∈ pick727, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src727,Fast.src728,Fast.src729,Fast.src730] : Bins) ++ ([Fast.src731,Fast.src732,Fast.src733,Fast.src734] : Bins)) ++ (([Fast.src735,Fast.src736,Fast.src737,Fast.src738] : Bins) ++ (([Fast.src739,Fast.src740,Fast.src741,Fast.src742] : Bins) ++ ([Fast.src743,Fast.src744,Fast.src745,Fast.src746] : Bins)))) ++ ((([Fast.src747,Fast.src748,Fast.src749,Fast.src750] : Bins) ++ (([Fast.src751,Fast.src752,Fast.src753,Fast.src754] : Bins) ++ ([Fast.src755,Fast.src756,Fast.src757,Fast.src758] : Bins))) ++ (([Fast.src759,Fast.src760,Fast.src761,Fast.src762] : Bins) ++ (([Fast.src763,Fast.src764,Fast.src765,Fast.src766] : Bins) ++ ([Fast.src767,Fast.src768] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one727),(List.all_eq_true.mp one731)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one735),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one739),(List.all_eq_true.mp one743)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one747),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one751),(List.all_eq_true.mp one755)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one759),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one763),(List.all_eq_true.mp one767)⟩)⟩)⟩)⟩)
#print axioms verified727
end Best
