import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick536 : Bins := [Fast.src536,Fast.src537,Fast.src538,Fast.src539,Fast.src540,Fast.src541,Fast.src542,Fast.src543,Fast.src544,Fast.src545,Fast.src546,Fast.src547,Fast.src548,Fast.src549,Fast.src550,Fast.src551,Fast.src552,Fast.src553,Fast.src554,Fast.src555,Fast.src556,Fast.src557,Fast.src558,Fast.src559,Fast.src560,Fast.src561,Fast.src562,Fast.src563,Fast.src564,Fast.src565,Fast.src566,Fast.src567,Fast.src568,Fast.src569,Fast.src570,Fast.src571,Fast.src572,Fast.src573,Fast.src574,Fast.src575,Fast.src576,Fast.src577,Fast.src578,Fast.src579,Fast.src580,Fast.src581,Fast.src582]
theorem one536 : ([Fast.src536,Fast.src537,Fast.src538,Fast.src539] : Bins).all (closed opts3) := by decide +kernel
theorem one540 : ([Fast.src540,Fast.src541,Fast.src542,Fast.src543] : Bins).all (closed opts3) := by decide +kernel
theorem one544 : ([Fast.src544,Fast.src545,Fast.src546,Fast.src547] : Bins).all (closed opts3) := by decide +kernel
theorem one548 : ([Fast.src548,Fast.src549,Fast.src550,Fast.src551] : Bins).all (closed opts3) := by decide +kernel
theorem one552 : ([Fast.src552,Fast.src553,Fast.src554,Fast.src555] : Bins).all (closed opts3) := by decide +kernel
theorem one556 : ([Fast.src556,Fast.src557,Fast.src558,Fast.src559] : Bins).all (closed opts3) := by decide +kernel
theorem one560 : ([Fast.src560,Fast.src561,Fast.src562,Fast.src563] : Bins).all (closed opts3) := by decide +kernel
theorem one564 : ([Fast.src564,Fast.src565,Fast.src566,Fast.src567] : Bins).all (closed opts3) := by decide +kernel
theorem one568 : ([Fast.src568,Fast.src569,Fast.src570,Fast.src571] : Bins).all (closed opts3) := by decide +kernel
theorem one572 : ([Fast.src572,Fast.src573,Fast.src574,Fast.src575] : Bins).all (closed opts3) := by decide +kernel
theorem one576 : ([Fast.src576,Fast.src577,Fast.src578,Fast.src579] : Bins).all (closed opts3) := by decide +kernel
theorem one580 : ([Fast.src580,Fast.src581,Fast.src582] : Bins).all (closed opts3) := by decide +kernel
theorem verified536 : ∀ s ∈ pick536, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src536,Fast.src537,Fast.src538,Fast.src539] : Bins) ++ (([Fast.src540,Fast.src541,Fast.src542,Fast.src543] : Bins) ++ ([Fast.src544,Fast.src545,Fast.src546,Fast.src547] : Bins))) ++ (([Fast.src548,Fast.src549,Fast.src550,Fast.src551] : Bins) ++ (([Fast.src552,Fast.src553,Fast.src554,Fast.src555] : Bins) ++ ([Fast.src556,Fast.src557,Fast.src558,Fast.src559] : Bins)))) ++ ((([Fast.src560,Fast.src561,Fast.src562,Fast.src563] : Bins) ++ (([Fast.src564,Fast.src565,Fast.src566,Fast.src567] : Bins) ++ ([Fast.src568,Fast.src569,Fast.src570,Fast.src571] : Bins))) ++ (([Fast.src572,Fast.src573,Fast.src574,Fast.src575] : Bins) ++ (([Fast.src576,Fast.src577,Fast.src578,Fast.src579] : Bins) ++ ([Fast.src580,Fast.src581,Fast.src582] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one536),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one540),(List.all_eq_true.mp one544)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one548),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one552),(List.all_eq_true.mp one556)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one560),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one564),(List.all_eq_true.mp one568)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one572),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one576),(List.all_eq_true.mp one580)⟩)⟩)⟩)⟩)
#print axioms verified536
end Best
