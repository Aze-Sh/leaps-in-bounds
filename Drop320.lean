import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick320 : Bins := [Fast.src320,Fast.src321,Fast.src322,Fast.src323,Fast.src324,Fast.src325,Fast.src326,Fast.src327,Fast.src328,Fast.src329,Fast.src330,Fast.src331,Fast.src332,Fast.src333,Fast.src334,Fast.src335,Fast.src336,Fast.src337,Fast.src338,Fast.src339,Fast.src340,Fast.src341,Fast.src342,Fast.src343,Fast.src344,Fast.src345,Fast.src346,Fast.src347,Fast.src348,Fast.src349,Fast.src350,Fast.src351,Fast.src352,Fast.src353,Fast.src354,Fast.src355,Fast.src356,Fast.src357,Fast.src358,Fast.src359,Fast.src360,Fast.src361,Fast.src362,Fast.src363,Fast.src364,Fast.src365,Fast.src366,Fast.src367]
theorem one320 : ([Fast.src320,Fast.src321,Fast.src322,Fast.src323] : Bins).all (closed opts3) := by decide +kernel
theorem one324 : ([Fast.src324,Fast.src325,Fast.src326,Fast.src327] : Bins).all (closed opts3) := by decide +kernel
theorem one328 : ([Fast.src328,Fast.src329,Fast.src330,Fast.src331] : Bins).all (closed opts3) := by decide +kernel
theorem one332 : ([Fast.src332,Fast.src333,Fast.src334,Fast.src335] : Bins).all (closed opts3) := by decide +kernel
theorem one336 : ([Fast.src336,Fast.src337,Fast.src338,Fast.src339] : Bins).all (closed opts3) := by decide +kernel
theorem one340 : ([Fast.src340,Fast.src341,Fast.src342,Fast.src343] : Bins).all (closed opts3) := by decide +kernel
theorem one344 : ([Fast.src344,Fast.src345,Fast.src346,Fast.src347] : Bins).all (closed opts3) := by decide +kernel
theorem one348 : ([Fast.src348,Fast.src349,Fast.src350,Fast.src351] : Bins).all (closed opts3) := by decide +kernel
theorem one352 : ([Fast.src352,Fast.src353,Fast.src354,Fast.src355] : Bins).all (closed opts3) := by decide +kernel
theorem one356 : ([Fast.src356,Fast.src357,Fast.src358,Fast.src359] : Bins).all (closed opts3) := by decide +kernel
theorem one360 : ([Fast.src360,Fast.src361,Fast.src362,Fast.src363] : Bins).all (closed opts3) := by decide +kernel
theorem one364 : ([Fast.src364,Fast.src365,Fast.src366,Fast.src367] : Bins).all (closed opts3) := by decide +kernel
theorem verified320 : ∀ s ∈ pick320, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src320,Fast.src321,Fast.src322,Fast.src323] : Bins) ++ (([Fast.src324,Fast.src325,Fast.src326,Fast.src327] : Bins) ++ ([Fast.src328,Fast.src329,Fast.src330,Fast.src331] : Bins))) ++ (([Fast.src332,Fast.src333,Fast.src334,Fast.src335] : Bins) ++ (([Fast.src336,Fast.src337,Fast.src338,Fast.src339] : Bins) ++ ([Fast.src340,Fast.src341,Fast.src342,Fast.src343] : Bins)))) ++ ((([Fast.src344,Fast.src345,Fast.src346,Fast.src347] : Bins) ++ (([Fast.src348,Fast.src349,Fast.src350,Fast.src351] : Bins) ++ ([Fast.src352,Fast.src353,Fast.src354,Fast.src355] : Bins))) ++ (([Fast.src356,Fast.src357,Fast.src358,Fast.src359] : Bins) ++ (([Fast.src360,Fast.src361,Fast.src362,Fast.src363] : Bins) ++ ([Fast.src364,Fast.src365,Fast.src366,Fast.src367] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one320),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one324),(List.all_eq_true.mp one328)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one332),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one336),(List.all_eq_true.mp one340)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one344),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one348),(List.all_eq_true.mp one352)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one356),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one360),(List.all_eq_true.mp one364)⟩)⟩)⟩)⟩)
#print axioms verified320
end Best
