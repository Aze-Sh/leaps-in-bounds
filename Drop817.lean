import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick817 : Bins := [Fast.src817,Fast.src818,Fast.src819,Fast.src820,Fast.src821,Fast.src822,Fast.src823,Fast.src824,Fast.src825,Fast.src826,Fast.src827,Fast.src828,Fast.src829,Fast.src830,Fast.src831,Fast.src832,Fast.src833,Fast.src834,Fast.src835,Fast.src836,Fast.src837,Fast.src838,Fast.src839,Fast.src840,Fast.src841,Fast.src842,Fast.src843,Fast.src844,Fast.src845,Fast.src846,Fast.src847,Fast.src848,Fast.src849,Fast.src850,Fast.src851,Fast.src852,Fast.src853,Fast.src854,Fast.src855,Fast.src856,Fast.src857,Fast.src858,Fast.src859,Fast.src860,Fast.src861,Fast.src862,Fast.src863,Fast.src864]
theorem one817 : ([Fast.src817,Fast.src818,Fast.src819,Fast.src820] : Bins).all (closed opts3) := by decide +kernel
theorem one821 : ([Fast.src821,Fast.src822,Fast.src823,Fast.src824] : Bins).all (closed opts3) := by decide +kernel
theorem one825 : ([Fast.src825,Fast.src826,Fast.src827,Fast.src828] : Bins).all (closed opts3) := by decide +kernel
theorem one829 : ([Fast.src829,Fast.src830,Fast.src831,Fast.src832] : Bins).all (closed opts3) := by decide +kernel
theorem one833 : ([Fast.src833,Fast.src834,Fast.src835,Fast.src836] : Bins).all (closed opts3) := by decide +kernel
theorem one837 : ([Fast.src837,Fast.src838,Fast.src839,Fast.src840] : Bins).all (closed opts3) := by decide +kernel
theorem one841 : ([Fast.src841,Fast.src842,Fast.src843,Fast.src844] : Bins).all (closed opts3) := by decide +kernel
theorem one845 : ([Fast.src845,Fast.src846,Fast.src847,Fast.src848] : Bins).all (closed opts3) := by decide +kernel
theorem one849 : ([Fast.src849,Fast.src850,Fast.src851,Fast.src852] : Bins).all (closed opts3) := by decide +kernel
theorem one853 : ([Fast.src853,Fast.src854,Fast.src855,Fast.src856] : Bins).all (closed opts3) := by decide +kernel
theorem one857 : ([Fast.src857,Fast.src858,Fast.src859,Fast.src860] : Bins).all (closed opts3) := by decide +kernel
theorem one861 : ([Fast.src861,Fast.src862,Fast.src863,Fast.src864] : Bins).all (closed opts3) := by decide +kernel
theorem verified817 : ∀ s ∈ pick817, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src817,Fast.src818,Fast.src819,Fast.src820] : Bins) ++ (([Fast.src821,Fast.src822,Fast.src823,Fast.src824] : Bins) ++ ([Fast.src825,Fast.src826,Fast.src827,Fast.src828] : Bins))) ++ (([Fast.src829,Fast.src830,Fast.src831,Fast.src832] : Bins) ++ (([Fast.src833,Fast.src834,Fast.src835,Fast.src836] : Bins) ++ ([Fast.src837,Fast.src838,Fast.src839,Fast.src840] : Bins)))) ++ ((([Fast.src841,Fast.src842,Fast.src843,Fast.src844] : Bins) ++ (([Fast.src845,Fast.src846,Fast.src847,Fast.src848] : Bins) ++ ([Fast.src849,Fast.src850,Fast.src851,Fast.src852] : Bins))) ++ (([Fast.src853,Fast.src854,Fast.src855,Fast.src856] : Bins) ++ (([Fast.src857,Fast.src858,Fast.src859,Fast.src860] : Bins) ++ ([Fast.src861,Fast.src862,Fast.src863,Fast.src864] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one817),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one821),(List.all_eq_true.mp one825)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one829),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one833),(List.all_eq_true.mp one837)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one841),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one845),(List.all_eq_true.mp one849)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one853),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one857),(List.all_eq_true.mp one861)⟩)⟩)⟩)⟩)
#print axioms verified817
end Best
