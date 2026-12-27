import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick272 : Bins := [Fast.src272,Fast.src273,Fast.src274,Fast.src275,Fast.src276,Fast.src277,Fast.src278,Fast.src279,Fast.src280,Fast.src281,Fast.src282,Fast.src283,Fast.src284,Fast.src285,Fast.src286,Fast.src287,Fast.src288,Fast.src289,Fast.src290,Fast.src291,Fast.src292,Fast.src293,Fast.src294,Fast.src295,Fast.src296,Fast.src297,Fast.src298,Fast.src299,Fast.src300,Fast.src301,Fast.src302,Fast.src303,Fast.src304,Fast.src305,Fast.src306,Fast.src307,Fast.src308,Fast.src309,Fast.src310,Fast.src311,Fast.src312,Fast.src313,Fast.src314,Fast.src315,Fast.src316,Fast.src317,Fast.src318,Fast.src319]
theorem one272 : ([Fast.src272,Fast.src273,Fast.src274,Fast.src275] : Bins).all (closed opts3) := by decide +kernel
theorem one276 : ([Fast.src276,Fast.src277,Fast.src278,Fast.src279] : Bins).all (closed opts3) := by decide +kernel
theorem one280 : ([Fast.src280,Fast.src281,Fast.src282,Fast.src283] : Bins).all (closed opts3) := by decide +kernel
theorem one284 : ([Fast.src284,Fast.src285,Fast.src286,Fast.src287] : Bins).all (closed opts3) := by decide +kernel
theorem one288 : ([Fast.src288,Fast.src289,Fast.src290,Fast.src291] : Bins).all (closed opts3) := by decide +kernel
theorem one292 : ([Fast.src292,Fast.src293,Fast.src294,Fast.src295] : Bins).all (closed opts3) := by decide +kernel
theorem one296 : ([Fast.src296,Fast.src297,Fast.src298,Fast.src299] : Bins).all (closed opts3) := by decide +kernel
theorem one300 : ([Fast.src300,Fast.src301,Fast.src302,Fast.src303] : Bins).all (closed opts3) := by decide +kernel
theorem one304 : ([Fast.src304,Fast.src305,Fast.src306,Fast.src307] : Bins).all (closed opts3) := by decide +kernel
theorem one308 : ([Fast.src308,Fast.src309,Fast.src310,Fast.src311] : Bins).all (closed opts3) := by decide +kernel
theorem one312 : ([Fast.src312,Fast.src313,Fast.src314,Fast.src315] : Bins).all (closed opts3) := by decide +kernel
theorem one316 : ([Fast.src316,Fast.src317,Fast.src318,Fast.src319] : Bins).all (closed opts3) := by decide +kernel
theorem verified272 : ∀ s ∈ pick272, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src272,Fast.src273,Fast.src274,Fast.src275] : Bins) ++ (([Fast.src276,Fast.src277,Fast.src278,Fast.src279] : Bins) ++ ([Fast.src280,Fast.src281,Fast.src282,Fast.src283] : Bins))) ++ (([Fast.src284,Fast.src285,Fast.src286,Fast.src287] : Bins) ++ (([Fast.src288,Fast.src289,Fast.src290,Fast.src291] : Bins) ++ ([Fast.src292,Fast.src293,Fast.src294,Fast.src295] : Bins)))) ++ ((([Fast.src296,Fast.src297,Fast.src298,Fast.src299] : Bins) ++ (([Fast.src300,Fast.src301,Fast.src302,Fast.src303] : Bins) ++ ([Fast.src304,Fast.src305,Fast.src306,Fast.src307] : Bins))) ++ (([Fast.src308,Fast.src309,Fast.src310,Fast.src311] : Bins) ++ (([Fast.src312,Fast.src313,Fast.src314,Fast.src315] : Bins) ++ ([Fast.src316,Fast.src317,Fast.src318,Fast.src319] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one272),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one276),(List.all_eq_true.mp one280)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one284),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one288),(List.all_eq_true.mp one292)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one296),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one300),(List.all_eq_true.mp one304)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one308),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one312),(List.all_eq_true.mp one316)⟩)⟩)⟩)⟩)
#print axioms verified272
end Best
