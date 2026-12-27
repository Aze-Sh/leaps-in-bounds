import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick368 : Bins := [Fast.src368,Fast.src369,Fast.src370,Fast.src371,Fast.src372,Fast.src373,Fast.src374,Fast.src375,Fast.src376,Fast.src377,Fast.src378,Fast.src379,Fast.src380,Fast.src381,Fast.src382,Fast.src383,Fast.src384,Fast.src385,Fast.src386,Fast.src387,Fast.src388,Fast.src389,Fast.src390,Fast.src391,Fast.src392,Fast.src393,Fast.src394]
theorem one368 : ([Fast.src368,Fast.src369,Fast.src370,Fast.src371] : Bins).all (closed opts3) := by decide +kernel
theorem one372 : ([Fast.src372,Fast.src373,Fast.src374,Fast.src375] : Bins).all (closed opts3) := by decide +kernel
theorem one376 : ([Fast.src376,Fast.src377,Fast.src378,Fast.src379] : Bins).all (closed opts3) := by decide +kernel
theorem one380 : ([Fast.src380,Fast.src381,Fast.src382,Fast.src383] : Bins).all (closed opts3) := by decide +kernel
theorem one384 : ([Fast.src384,Fast.src385,Fast.src386,Fast.src387] : Bins).all (closed opts3) := by decide +kernel
theorem one388 : ([Fast.src388,Fast.src389,Fast.src390,Fast.src391] : Bins).all (closed opts3) := by decide +kernel
theorem one392 : ([Fast.src392,Fast.src393,Fast.src394] : Bins).all (closed opts3) := by decide +kernel
theorem verified368 : ∀ s ∈ pick368, closed opts3 s = true := by
  change ∀ s ∈ ((([Fast.src368,Fast.src369,Fast.src370,Fast.src371] : Bins) ++ (([Fast.src372,Fast.src373,Fast.src374,Fast.src375] : Bins) ++ ([Fast.src376,Fast.src377,Fast.src378,Fast.src379] : Bins))) ++ ((([Fast.src380,Fast.src381,Fast.src382,Fast.src383] : Bins) ++ ([Fast.src384,Fast.src385,Fast.src386,Fast.src387] : Bins)) ++ (([Fast.src388,Fast.src389,Fast.src390,Fast.src391] : Bins) ++ ([Fast.src392,Fast.src393,Fast.src394] : Bins)))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one368),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one372),(List.all_eq_true.mp one376)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one380),(List.all_eq_true.mp one384)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one388),(List.all_eq_true.mp one392)⟩)⟩)⟩)
#print axioms verified368
end Best
