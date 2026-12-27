import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick679 : Bins := [Fast.src679,Fast.src680,Fast.src681,Fast.src682,Fast.src683,Fast.src684,Fast.src685,Fast.src686,Fast.src687,Fast.src688,Fast.src689,Fast.src690,Fast.src691,Fast.src692,Fast.src693,Fast.src694,Fast.src695,Fast.src696,Fast.src697,Fast.src698,Fast.src699,Fast.src700,Fast.src701,Fast.src702,Fast.src703,Fast.src704,Fast.src705,Fast.src706,Fast.src707,Fast.src708,Fast.src709,Fast.src710,Fast.src711,Fast.src712,Fast.src713,Fast.src714,Fast.src715,Fast.src716,Fast.src717,Fast.src718,Fast.src719,Fast.src720,Fast.src721,Fast.src722,Fast.src723,Fast.src724,Fast.src725,Fast.src726]
theorem one679 : ([Fast.src679,Fast.src680,Fast.src681,Fast.src682] : Bins).all (closed opts3) := by decide +kernel
theorem one683 : ([Fast.src683,Fast.src684,Fast.src685,Fast.src686] : Bins).all (closed opts3) := by decide +kernel
theorem one687 : ([Fast.src687,Fast.src688,Fast.src689,Fast.src690] : Bins).all (closed opts3) := by decide +kernel
theorem one691 : ([Fast.src691,Fast.src692,Fast.src693,Fast.src694] : Bins).all (closed opts3) := by decide +kernel
theorem one695 : ([Fast.src695,Fast.src696,Fast.src697,Fast.src698] : Bins).all (closed opts3) := by decide +kernel
theorem one699 : ([Fast.src699,Fast.src700,Fast.src701,Fast.src702] : Bins).all (closed opts3) := by decide +kernel
theorem one703 : ([Fast.src703,Fast.src704,Fast.src705,Fast.src706] : Bins).all (closed opts3) := by decide +kernel
theorem one707 : ([Fast.src707,Fast.src708,Fast.src709,Fast.src710] : Bins).all (closed opts3) := by decide +kernel
theorem one711 : ([Fast.src711,Fast.src712,Fast.src713,Fast.src714] : Bins).all (closed opts3) := by decide +kernel
theorem one715 : ([Fast.src715,Fast.src716,Fast.src717,Fast.src718] : Bins).all (closed opts3) := by decide +kernel
theorem one719 : ([Fast.src719,Fast.src720,Fast.src721,Fast.src722] : Bins).all (closed opts3) := by decide +kernel
theorem one723 : ([Fast.src723,Fast.src724,Fast.src725,Fast.src726] : Bins).all (closed opts3) := by decide +kernel
theorem verified679 : ∀ s ∈ pick679, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src679,Fast.src680,Fast.src681,Fast.src682] : Bins) ++ (([Fast.src683,Fast.src684,Fast.src685,Fast.src686] : Bins) ++ ([Fast.src687,Fast.src688,Fast.src689,Fast.src690] : Bins))) ++ (([Fast.src691,Fast.src692,Fast.src693,Fast.src694] : Bins) ++ (([Fast.src695,Fast.src696,Fast.src697,Fast.src698] : Bins) ++ ([Fast.src699,Fast.src700,Fast.src701,Fast.src702] : Bins)))) ++ ((([Fast.src703,Fast.src704,Fast.src705,Fast.src706] : Bins) ++ (([Fast.src707,Fast.src708,Fast.src709,Fast.src710] : Bins) ++ ([Fast.src711,Fast.src712,Fast.src713,Fast.src714] : Bins))) ++ (([Fast.src715,Fast.src716,Fast.src717,Fast.src718] : Bins) ++ (([Fast.src719,Fast.src720,Fast.src721,Fast.src722] : Bins) ++ ([Fast.src723,Fast.src724,Fast.src725,Fast.src726] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one679),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one683),(List.all_eq_true.mp one687)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one691),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one695),(List.all_eq_true.mp one699)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one703),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one707),(List.all_eq_true.mp one711)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one715),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one719),(List.all_eq_true.mp one723)⟩)⟩)⟩)⟩)
#print axioms verified679
end Best
