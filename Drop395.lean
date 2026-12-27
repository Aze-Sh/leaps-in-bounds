import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick395 : Bins := [Fast.src395,Fast.src396,Fast.src397,Fast.src398,Fast.src399,Fast.src400,Fast.src401,Fast.src402,Fast.src403,Fast.src404,Fast.src405,Fast.src406,Fast.src407,Fast.src408,Fast.src409,Fast.src410,Fast.src411,Fast.src412,Fast.src413,Fast.src414,Fast.src415,Fast.src416,Fast.src417,Fast.src418,Fast.src419,Fast.src420,Fast.src421,Fast.src422,Fast.src423,Fast.src424,Fast.src425,Fast.src426,Fast.src427,Fast.src428,Fast.src429,Fast.src430,Fast.src431,Fast.src432,Fast.src433,Fast.src434,Fast.src435,Fast.src436,Fast.src437,Fast.src438,Fast.src439,Fast.src440,Fast.src441,Fast.src442]
theorem one395 : ([Fast.src395,Fast.src396,Fast.src397,Fast.src398] : Bins).all (closed opts3) := by decide +kernel
theorem one399 : ([Fast.src399,Fast.src400,Fast.src401,Fast.src402] : Bins).all (closed opts3) := by decide +kernel
theorem one403 : ([Fast.src403,Fast.src404,Fast.src405,Fast.src406] : Bins).all (closed opts3) := by decide +kernel
theorem one407 : ([Fast.src407,Fast.src408,Fast.src409,Fast.src410] : Bins).all (closed opts3) := by decide +kernel
theorem one411 : ([Fast.src411,Fast.src412,Fast.src413,Fast.src414] : Bins).all (closed opts3) := by decide +kernel
theorem one415 : ([Fast.src415,Fast.src416,Fast.src417,Fast.src418] : Bins).all (closed opts3) := by decide +kernel
theorem one419 : ([Fast.src419,Fast.src420,Fast.src421,Fast.src422] : Bins).all (closed opts3) := by decide +kernel
theorem one423 : ([Fast.src423,Fast.src424,Fast.src425,Fast.src426] : Bins).all (closed opts3) := by decide +kernel
theorem one427 : ([Fast.src427,Fast.src428,Fast.src429,Fast.src430] : Bins).all (closed opts3) := by decide +kernel
theorem one431 : ([Fast.src431,Fast.src432,Fast.src433,Fast.src434] : Bins).all (closed opts3) := by decide +kernel
theorem one435 : ([Fast.src435,Fast.src436,Fast.src437,Fast.src438] : Bins).all (closed opts3) := by decide +kernel
theorem one439 : ([Fast.src439,Fast.src440,Fast.src441,Fast.src442] : Bins).all (closed opts3) := by decide +kernel
theorem verified395 : ∀ s ∈ pick395, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src395,Fast.src396,Fast.src397,Fast.src398] : Bins) ++ (([Fast.src399,Fast.src400,Fast.src401,Fast.src402] : Bins) ++ ([Fast.src403,Fast.src404,Fast.src405,Fast.src406] : Bins))) ++ (([Fast.src407,Fast.src408,Fast.src409,Fast.src410] : Bins) ++ (([Fast.src411,Fast.src412,Fast.src413,Fast.src414] : Bins) ++ ([Fast.src415,Fast.src416,Fast.src417,Fast.src418] : Bins)))) ++ ((([Fast.src419,Fast.src420,Fast.src421,Fast.src422] : Bins) ++ (([Fast.src423,Fast.src424,Fast.src425,Fast.src426] : Bins) ++ ([Fast.src427,Fast.src428,Fast.src429,Fast.src430] : Bins))) ++ (([Fast.src431,Fast.src432,Fast.src433,Fast.src434] : Bins) ++ (([Fast.src435,Fast.src436,Fast.src437,Fast.src438] : Bins) ++ ([Fast.src439,Fast.src440,Fast.src441,Fast.src442] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one395),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one399),(List.all_eq_true.mp one403)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one407),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one411),(List.all_eq_true.mp one415)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one419),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one423),(List.all_eq_true.mp one427)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one431),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one435),(List.all_eq_true.mp one439)⟩)⟩)⟩)⟩)
#print axioms verified395
end Best
