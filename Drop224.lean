import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick224 : Bins := [Fast.src224,Fast.src225,Fast.src226,Fast.src227,Fast.src228,Fast.src229,Fast.src230,Fast.src231,Fast.src232,Fast.src233,Fast.src234,Fast.src235,Fast.src236,Fast.src237,Fast.src238,Fast.src239,Fast.src240,Fast.src241,Fast.src242,Fast.src243,Fast.src244,Fast.src245,Fast.src246,Fast.src247,Fast.src248,Fast.src249,Fast.src250,Fast.src251,Fast.src252,Fast.src253,Fast.src254,Fast.src255,Fast.src256,Fast.src257,Fast.src258,Fast.src259,Fast.src260,Fast.src261,Fast.src262,Fast.src263,Fast.src264,Fast.src265,Fast.src266,Fast.src267,Fast.src268,Fast.src269,Fast.src270,Fast.src271]
theorem one224 : ([Fast.src224,Fast.src225,Fast.src226,Fast.src227] : Bins).all (closed opts3) := by decide +kernel
theorem one228 : ([Fast.src228,Fast.src229,Fast.src230,Fast.src231] : Bins).all (closed opts3) := by decide +kernel
theorem one232 : ([Fast.src232,Fast.src233,Fast.src234,Fast.src235] : Bins).all (closed opts3) := by decide +kernel
theorem one236 : ([Fast.src236,Fast.src237,Fast.src238,Fast.src239] : Bins).all (closed opts3) := by decide +kernel
theorem one240 : ([Fast.src240,Fast.src241,Fast.src242,Fast.src243] : Bins).all (closed opts3) := by decide +kernel
theorem one244 : ([Fast.src244,Fast.src245,Fast.src246,Fast.src247] : Bins).all (closed opts3) := by decide +kernel
theorem one248 : ([Fast.src248,Fast.src249,Fast.src250,Fast.src251] : Bins).all (closed opts3) := by decide +kernel
theorem one252 : ([Fast.src252,Fast.src253,Fast.src254,Fast.src255] : Bins).all (closed opts3) := by decide +kernel
theorem one256 : ([Fast.src256,Fast.src257,Fast.src258,Fast.src259] : Bins).all (closed opts3) := by decide +kernel
theorem one260 : ([Fast.src260,Fast.src261,Fast.src262,Fast.src263] : Bins).all (closed opts3) := by decide +kernel
theorem one264 : ([Fast.src264,Fast.src265,Fast.src266,Fast.src267] : Bins).all (closed opts3) := by decide +kernel
theorem one268 : ([Fast.src268,Fast.src269,Fast.src270,Fast.src271] : Bins).all (closed opts3) := by decide +kernel
theorem verified224 : ∀ s ∈ pick224, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src224,Fast.src225,Fast.src226,Fast.src227] : Bins) ++ (([Fast.src228,Fast.src229,Fast.src230,Fast.src231] : Bins) ++ ([Fast.src232,Fast.src233,Fast.src234,Fast.src235] : Bins))) ++ (([Fast.src236,Fast.src237,Fast.src238,Fast.src239] : Bins) ++ (([Fast.src240,Fast.src241,Fast.src242,Fast.src243] : Bins) ++ ([Fast.src244,Fast.src245,Fast.src246,Fast.src247] : Bins)))) ++ ((([Fast.src248,Fast.src249,Fast.src250,Fast.src251] : Bins) ++ (([Fast.src252,Fast.src253,Fast.src254,Fast.src255] : Bins) ++ ([Fast.src256,Fast.src257,Fast.src258,Fast.src259] : Bins))) ++ (([Fast.src260,Fast.src261,Fast.src262,Fast.src263] : Bins) ++ (([Fast.src264,Fast.src265,Fast.src266,Fast.src267] : Bins) ++ ([Fast.src268,Fast.src269,Fast.src270,Fast.src271] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one224),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one228),(List.all_eq_true.mp one232)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one236),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one240),(List.all_eq_true.mp one244)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one248),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one252),(List.all_eq_true.mp one256)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one260),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one264),(List.all_eq_true.mp one268)⟩)⟩)⟩)⟩)
#print axioms verified224
end Best
