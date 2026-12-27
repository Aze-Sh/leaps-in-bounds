import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick769 : Bins := [Fast.src769,Fast.src770,Fast.src771,Fast.src772,Fast.src773,Fast.src774,Fast.src775,Fast.src776,Fast.src777,Fast.src778,Fast.src779,Fast.src780,Fast.src781,Fast.src782,Fast.src783,Fast.src784,Fast.src785,Fast.src786,Fast.src787,Fast.src788,Fast.src789,Fast.src790,Fast.src791,Fast.src792,Fast.src793,Fast.src794,Fast.src795,Fast.src796,Fast.src797,Fast.src798,Fast.src799,Fast.src800,Fast.src801,Fast.src802,Fast.src803,Fast.src804,Fast.src805,Fast.src806,Fast.src807,Fast.src808,Fast.src809,Fast.src810,Fast.src811,Fast.src812,Fast.src813,Fast.src814,Fast.src815,Fast.src816]
theorem one769 : ([Fast.src769,Fast.src770,Fast.src771,Fast.src772] : Bins).all (closed opts3) := by decide +kernel
theorem one773 : ([Fast.src773,Fast.src774,Fast.src775,Fast.src776] : Bins).all (closed opts3) := by decide +kernel
theorem one777 : ([Fast.src777,Fast.src778,Fast.src779,Fast.src780] : Bins).all (closed opts3) := by decide +kernel
theorem one781 : ([Fast.src781,Fast.src782,Fast.src783,Fast.src784] : Bins).all (closed opts3) := by decide +kernel
theorem one785 : ([Fast.src785,Fast.src786,Fast.src787,Fast.src788] : Bins).all (closed opts3) := by decide +kernel
theorem one789 : ([Fast.src789,Fast.src790,Fast.src791,Fast.src792] : Bins).all (closed opts3) := by decide +kernel
theorem one793 : ([Fast.src793,Fast.src794,Fast.src795,Fast.src796] : Bins).all (closed opts3) := by decide +kernel
theorem one797 : ([Fast.src797,Fast.src798,Fast.src799,Fast.src800] : Bins).all (closed opts3) := by decide +kernel
theorem one801 : ([Fast.src801,Fast.src802,Fast.src803,Fast.src804] : Bins).all (closed opts3) := by decide +kernel
theorem one805 : ([Fast.src805,Fast.src806,Fast.src807,Fast.src808] : Bins).all (closed opts3) := by decide +kernel
theorem one809 : ([Fast.src809,Fast.src810,Fast.src811,Fast.src812] : Bins).all (closed opts3) := by decide +kernel
theorem one813 : ([Fast.src813,Fast.src814,Fast.src815,Fast.src816] : Bins).all (closed opts3) := by decide +kernel
theorem verified769 : ∀ s ∈ pick769, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src769,Fast.src770,Fast.src771,Fast.src772] : Bins) ++ (([Fast.src773,Fast.src774,Fast.src775,Fast.src776] : Bins) ++ ([Fast.src777,Fast.src778,Fast.src779,Fast.src780] : Bins))) ++ (([Fast.src781,Fast.src782,Fast.src783,Fast.src784] : Bins) ++ (([Fast.src785,Fast.src786,Fast.src787,Fast.src788] : Bins) ++ ([Fast.src789,Fast.src790,Fast.src791,Fast.src792] : Bins)))) ++ ((([Fast.src793,Fast.src794,Fast.src795,Fast.src796] : Bins) ++ (([Fast.src797,Fast.src798,Fast.src799,Fast.src800] : Bins) ++ ([Fast.src801,Fast.src802,Fast.src803,Fast.src804] : Bins))) ++ (([Fast.src805,Fast.src806,Fast.src807,Fast.src808] : Bins) ++ (([Fast.src809,Fast.src810,Fast.src811,Fast.src812] : Bins) ++ ([Fast.src813,Fast.src814,Fast.src815,Fast.src816] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one769),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one773),(List.all_eq_true.mp one777)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one781),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one785),(List.all_eq_true.mp one789)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one793),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one797),(List.all_eq_true.mp one801)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one805),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one809),(List.all_eq_true.mp one813)⟩)⟩)⟩)⟩)
#print axioms verified769
end Best
