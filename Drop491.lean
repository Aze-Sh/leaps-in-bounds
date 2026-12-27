import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick491 : Bins := [Fast.src491,Fast.src492,Fast.src493,Fast.src494,Fast.src495,Fast.src496,Fast.src497,Fast.src498,Fast.src499,Fast.src500,Fast.src501,Fast.src502,Fast.src503,Fast.src504,Fast.src505,Fast.src506,Fast.src507,Fast.src508,Fast.src509,Fast.src510,Fast.src511,Fast.src512,Fast.src513,Fast.src514,Fast.src515,Fast.src516,Fast.src517,Fast.src518,Fast.src519,Fast.src520,Fast.src521,Fast.src522,Fast.src523,Fast.src524,Fast.src525,Fast.src526,Fast.src527,Fast.src528,Fast.src529,Fast.src530,Fast.src531,Fast.src532,Fast.src533,Fast.src534,Fast.src535]
theorem one491 : ([Fast.src491,Fast.src492,Fast.src493,Fast.src494] : Bins).all (closed opts3) := by decide +kernel
theorem one495 : ([Fast.src495,Fast.src496,Fast.src497,Fast.src498] : Bins).all (closed opts3) := by decide +kernel
theorem one499 : ([Fast.src499,Fast.src500,Fast.src501,Fast.src502] : Bins).all (closed opts3) := by decide +kernel
theorem one503 : ([Fast.src503,Fast.src504,Fast.src505,Fast.src506] : Bins).all (closed opts3) := by decide +kernel
theorem one507 : ([Fast.src507,Fast.src508,Fast.src509,Fast.src510] : Bins).all (closed opts3) := by decide +kernel
theorem one511 : ([Fast.src511,Fast.src512,Fast.src513,Fast.src514] : Bins).all (closed opts3) := by decide +kernel
theorem one515 : ([Fast.src515,Fast.src516,Fast.src517,Fast.src518] : Bins).all (closed opts3) := by decide +kernel
theorem one519 : ([Fast.src519,Fast.src520,Fast.src521,Fast.src522] : Bins).all (closed opts3) := by decide +kernel
theorem one523 : ([Fast.src523,Fast.src524,Fast.src525,Fast.src526] : Bins).all (closed opts3) := by decide +kernel
theorem one527 : ([Fast.src527,Fast.src528,Fast.src529,Fast.src530] : Bins).all (closed opts3) := by decide +kernel
theorem one531 : ([Fast.src531,Fast.src532,Fast.src533,Fast.src534] : Bins).all (closed opts3) := by decide +kernel
theorem one535 : ([Fast.src535] : Bins).all (closed opts3) := by decide +kernel
theorem verified491 : ∀ s ∈ pick491, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src491,Fast.src492,Fast.src493,Fast.src494] : Bins) ++ (([Fast.src495,Fast.src496,Fast.src497,Fast.src498] : Bins) ++ ([Fast.src499,Fast.src500,Fast.src501,Fast.src502] : Bins))) ++ (([Fast.src503,Fast.src504,Fast.src505,Fast.src506] : Bins) ++ (([Fast.src507,Fast.src508,Fast.src509,Fast.src510] : Bins) ++ ([Fast.src511,Fast.src512,Fast.src513,Fast.src514] : Bins)))) ++ ((([Fast.src515,Fast.src516,Fast.src517,Fast.src518] : Bins) ++ (([Fast.src519,Fast.src520,Fast.src521,Fast.src522] : Bins) ++ ([Fast.src523,Fast.src524,Fast.src525,Fast.src526] : Bins))) ++ (([Fast.src527,Fast.src528,Fast.src529,Fast.src530] : Bins) ++ (([Fast.src531,Fast.src532,Fast.src533,Fast.src534] : Bins) ++ ([Fast.src535] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one491),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one495),(List.all_eq_true.mp one499)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one503),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one507),(List.all_eq_true.mp one511)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one515),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one519),(List.all_eq_true.mp one523)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one527),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one531),(List.all_eq_true.mp one535)⟩)⟩)⟩)⟩)
#print axioms verified491
end Best
