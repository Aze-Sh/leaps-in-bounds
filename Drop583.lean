import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick583 : Bins := [Fast.src583,Fast.src584,Fast.src585,Fast.src586,Fast.src587,Fast.src588,Fast.src589,Fast.src590,Fast.src591,Fast.src592,Fast.src593,Fast.src594,Fast.src595,Fast.src596,Fast.src597,Fast.src598,Fast.src599,Fast.src600,Fast.src601,Fast.src602,Fast.src603,Fast.src604,Fast.src605,Fast.src606,Fast.src607,Fast.src608,Fast.src609,Fast.src610,Fast.src611,Fast.src612,Fast.src613,Fast.src614,Fast.src615,Fast.src616,Fast.src617,Fast.src618,Fast.src619,Fast.src620,Fast.src621,Fast.src622,Fast.src623,Fast.src624,Fast.src625,Fast.src626,Fast.src627,Fast.src628,Fast.src629,Fast.src630]
theorem one583 : ([Fast.src583,Fast.src584,Fast.src585,Fast.src586] : Bins).all (closed opts3) := by decide +kernel
theorem one587 : ([Fast.src587,Fast.src588,Fast.src589,Fast.src590] : Bins).all (closed opts3) := by decide +kernel
theorem one591 : ([Fast.src591,Fast.src592,Fast.src593,Fast.src594] : Bins).all (closed opts3) := by decide +kernel
theorem one595 : ([Fast.src595,Fast.src596,Fast.src597,Fast.src598] : Bins).all (closed opts3) := by decide +kernel
theorem one599 : ([Fast.src599,Fast.src600,Fast.src601,Fast.src602] : Bins).all (closed opts3) := by decide +kernel
theorem one603 : ([Fast.src603,Fast.src604,Fast.src605,Fast.src606] : Bins).all (closed opts3) := by decide +kernel
theorem one607 : ([Fast.src607,Fast.src608,Fast.src609,Fast.src610] : Bins).all (closed opts3) := by decide +kernel
theorem one611 : ([Fast.src611,Fast.src612,Fast.src613,Fast.src614] : Bins).all (closed opts3) := by decide +kernel
theorem one615 : ([Fast.src615,Fast.src616,Fast.src617,Fast.src618] : Bins).all (closed opts3) := by decide +kernel
theorem one619 : ([Fast.src619,Fast.src620,Fast.src621,Fast.src622] : Bins).all (closed opts3) := by decide +kernel
theorem one623 : ([Fast.src623,Fast.src624,Fast.src625,Fast.src626] : Bins).all (closed opts3) := by decide +kernel
theorem one627 : ([Fast.src627,Fast.src628,Fast.src629,Fast.src630] : Bins).all (closed opts3) := by decide +kernel
theorem verified583 : ∀ s ∈ pick583, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src583,Fast.src584,Fast.src585,Fast.src586] : Bins) ++ (([Fast.src587,Fast.src588,Fast.src589,Fast.src590] : Bins) ++ ([Fast.src591,Fast.src592,Fast.src593,Fast.src594] : Bins))) ++ (([Fast.src595,Fast.src596,Fast.src597,Fast.src598] : Bins) ++ (([Fast.src599,Fast.src600,Fast.src601,Fast.src602] : Bins) ++ ([Fast.src603,Fast.src604,Fast.src605,Fast.src606] : Bins)))) ++ ((([Fast.src607,Fast.src608,Fast.src609,Fast.src610] : Bins) ++ (([Fast.src611,Fast.src612,Fast.src613,Fast.src614] : Bins) ++ ([Fast.src615,Fast.src616,Fast.src617,Fast.src618] : Bins))) ++ (([Fast.src619,Fast.src620,Fast.src621,Fast.src622] : Bins) ++ (([Fast.src623,Fast.src624,Fast.src625,Fast.src626] : Bins) ++ ([Fast.src627,Fast.src628,Fast.src629,Fast.src630] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one583),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one587),(List.all_eq_true.mp one591)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one595),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one599),(List.all_eq_true.mp one603)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one607),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one611),(List.all_eq_true.mp one615)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one619),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one623),(List.all_eq_true.mp one627)⟩)⟩)⟩)⟩)
#print axioms verified583
end Best
