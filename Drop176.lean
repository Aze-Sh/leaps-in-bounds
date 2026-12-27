import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick176 : Bins := [Fast.src176,Fast.src177,Fast.src178,Fast.src179,Fast.src180,Fast.src181,Fast.src182,Fast.src183,Fast.src184,Fast.src185,Fast.src186,Fast.src187,Fast.src188,Fast.src189,Fast.src190,Fast.src191,Fast.src192,Fast.src193,Fast.src194,Fast.src195,Fast.src196,Fast.src197,Fast.src198,Fast.src199,Fast.src200,Fast.src201,Fast.src202,Fast.src203,Fast.src204,Fast.src205,Fast.src206,Fast.src207,Fast.src208,Fast.src209,Fast.src210,Fast.src211,Fast.src212,Fast.src213,Fast.src214,Fast.src215,Fast.src216,Fast.src217,Fast.src218,Fast.src219,Fast.src220,Fast.src221,Fast.src222,Fast.src223]
theorem one176 : ([Fast.src176,Fast.src177,Fast.src178,Fast.src179] : Bins).all (closed opts3) := by decide +kernel
theorem one180 : ([Fast.src180,Fast.src181,Fast.src182,Fast.src183] : Bins).all (closed opts3) := by decide +kernel
theorem one184 : ([Fast.src184,Fast.src185,Fast.src186,Fast.src187] : Bins).all (closed opts3) := by decide +kernel
theorem one188 : ([Fast.src188,Fast.src189,Fast.src190,Fast.src191] : Bins).all (closed opts3) := by decide +kernel
theorem one192 : ([Fast.src192,Fast.src193,Fast.src194,Fast.src195] : Bins).all (closed opts3) := by decide +kernel
theorem one196 : ([Fast.src196,Fast.src197,Fast.src198,Fast.src199] : Bins).all (closed opts3) := by decide +kernel
theorem one200 : ([Fast.src200,Fast.src201,Fast.src202,Fast.src203] : Bins).all (closed opts3) := by decide +kernel
theorem one204 : ([Fast.src204,Fast.src205,Fast.src206,Fast.src207] : Bins).all (closed opts3) := by decide +kernel
theorem one208 : ([Fast.src208,Fast.src209,Fast.src210,Fast.src211] : Bins).all (closed opts3) := by decide +kernel
theorem one212 : ([Fast.src212,Fast.src213,Fast.src214,Fast.src215] : Bins).all (closed opts3) := by decide +kernel
theorem one216 : ([Fast.src216,Fast.src217,Fast.src218,Fast.src219] : Bins).all (closed opts3) := by decide +kernel
theorem one220 : ([Fast.src220,Fast.src221,Fast.src222,Fast.src223] : Bins).all (closed opts3) := by decide +kernel
theorem verified176 : ∀ s ∈ pick176, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src176,Fast.src177,Fast.src178,Fast.src179] : Bins) ++ (([Fast.src180,Fast.src181,Fast.src182,Fast.src183] : Bins) ++ ([Fast.src184,Fast.src185,Fast.src186,Fast.src187] : Bins))) ++ (([Fast.src188,Fast.src189,Fast.src190,Fast.src191] : Bins) ++ (([Fast.src192,Fast.src193,Fast.src194,Fast.src195] : Bins) ++ ([Fast.src196,Fast.src197,Fast.src198,Fast.src199] : Bins)))) ++ ((([Fast.src200,Fast.src201,Fast.src202,Fast.src203] : Bins) ++ (([Fast.src204,Fast.src205,Fast.src206,Fast.src207] : Bins) ++ ([Fast.src208,Fast.src209,Fast.src210,Fast.src211] : Bins))) ++ (([Fast.src212,Fast.src213,Fast.src214,Fast.src215] : Bins) ++ (([Fast.src216,Fast.src217,Fast.src218,Fast.src219] : Bins) ++ ([Fast.src220,Fast.src221,Fast.src222,Fast.src223] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one176),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one180),(List.all_eq_true.mp one184)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one188),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one192),(List.all_eq_true.mp one196)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one200),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one204),(List.all_eq_true.mp one208)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one212),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one216),(List.all_eq_true.mp one220)⟩)⟩)⟩)⟩)
#print axioms verified176
end Best
