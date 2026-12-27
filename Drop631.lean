import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick631 : Bins := [Fast.src631,Fast.src632,Fast.src633,Fast.src634,Fast.src635,Fast.src636,Fast.src637,Fast.src638,Fast.src639,Fast.src640,Fast.src641,Fast.src642,Fast.src643,Fast.src644,Fast.src645,Fast.src646,Fast.src647,Fast.src648,Fast.src649,Fast.src650,Fast.src651,Fast.src652,Fast.src653,Fast.src654,Fast.src655,Fast.src656,Fast.src657,Fast.src658,Fast.src659,Fast.src660,Fast.src661,Fast.src662,Fast.src663,Fast.src664,Fast.src665,Fast.src666,Fast.src667,Fast.src668,Fast.src669,Fast.src670,Fast.src671,Fast.src672,Fast.src673,Fast.src674,Fast.src675,Fast.src676,Fast.src677,Fast.src678]
theorem one631 : ([Fast.src631,Fast.src632,Fast.src633,Fast.src634] : Bins).all (closed opts3) := by decide +kernel
theorem one635 : ([Fast.src635,Fast.src636,Fast.src637,Fast.src638] : Bins).all (closed opts3) := by decide +kernel
theorem one639 : ([Fast.src639,Fast.src640,Fast.src641,Fast.src642] : Bins).all (closed opts3) := by decide +kernel
theorem one643 : ([Fast.src643,Fast.src644,Fast.src645,Fast.src646] : Bins).all (closed opts3) := by decide +kernel
theorem one647 : ([Fast.src647,Fast.src648,Fast.src649,Fast.src650] : Bins).all (closed opts3) := by decide +kernel
theorem one651 : ([Fast.src651,Fast.src652,Fast.src653,Fast.src654] : Bins).all (closed opts3) := by decide +kernel
theorem one655 : ([Fast.src655,Fast.src656,Fast.src657,Fast.src658] : Bins).all (closed opts3) := by decide +kernel
theorem one659 : ([Fast.src659,Fast.src660,Fast.src661,Fast.src662] : Bins).all (closed opts3) := by decide +kernel
theorem one663 : ([Fast.src663,Fast.src664,Fast.src665,Fast.src666] : Bins).all (closed opts3) := by decide +kernel
theorem one667 : ([Fast.src667,Fast.src668,Fast.src669,Fast.src670] : Bins).all (closed opts3) := by decide +kernel
theorem one671 : ([Fast.src671,Fast.src672,Fast.src673,Fast.src674] : Bins).all (closed opts3) := by decide +kernel
theorem one675 : ([Fast.src675,Fast.src676,Fast.src677,Fast.src678] : Bins).all (closed opts3) := by decide +kernel
theorem verified631 : ∀ s ∈ pick631, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src631,Fast.src632,Fast.src633,Fast.src634] : Bins) ++ (([Fast.src635,Fast.src636,Fast.src637,Fast.src638] : Bins) ++ ([Fast.src639,Fast.src640,Fast.src641,Fast.src642] : Bins))) ++ (([Fast.src643,Fast.src644,Fast.src645,Fast.src646] : Bins) ++ (([Fast.src647,Fast.src648,Fast.src649,Fast.src650] : Bins) ++ ([Fast.src651,Fast.src652,Fast.src653,Fast.src654] : Bins)))) ++ ((([Fast.src655,Fast.src656,Fast.src657,Fast.src658] : Bins) ++ (([Fast.src659,Fast.src660,Fast.src661,Fast.src662] : Bins) ++ ([Fast.src663,Fast.src664,Fast.src665,Fast.src666] : Bins))) ++ (([Fast.src667,Fast.src668,Fast.src669,Fast.src670] : Bins) ++ (([Fast.src671,Fast.src672,Fast.src673,Fast.src674] : Bins) ++ ([Fast.src675,Fast.src676,Fast.src677,Fast.src678] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one631),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one635),(List.all_eq_true.mp one639)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one643),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one647),(List.all_eq_true.mp one651)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one655),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one659),(List.all_eq_true.mp one663)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one667),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one671),(List.all_eq_true.mp one675)⟩)⟩)⟩)⟩)
#print axioms verified631
end Best
