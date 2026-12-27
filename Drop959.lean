import FixedSets
namespace Best
open F5 (Bucket Bins)
set_option maxRecDepth 85000
set_option maxHeartbeats 190000000
def pick959 : Bins := [Fast.src959,Fast.src960,Fast.src961,Fast.src962,Fast.src963,Fast.src964,Fast.src965,Fast.src966,Fast.src967,Fast.src968,Fast.src969,Fast.src970,Fast.src971,Fast.src972,Fast.src973,Fast.src974,Fast.src975,Fast.src976,Fast.src977,Fast.src978,Fast.src979,Fast.src980,Fast.src981,Fast.src982,Fast.src983,Fast.src984,Fast.src985,Fast.src986,Fast.src987,Fast.src988,Fast.src989,Fast.src990,Fast.src991,Fast.src992,Fast.src993,Fast.src994,Fast.src995,Fast.src996]
theorem one959 : ([Fast.src959,Fast.src960,Fast.src961,Fast.src962] : Bins).all (closed opts3) := by decide +kernel
theorem one963 : ([Fast.src963,Fast.src964,Fast.src965,Fast.src966] : Bins).all (closed opts3) := by decide +kernel
theorem one967 : ([Fast.src967,Fast.src968,Fast.src969,Fast.src970] : Bins).all (closed opts3) := by decide +kernel
theorem one971 : ([Fast.src971,Fast.src972,Fast.src973,Fast.src974] : Bins).all (closed opts3) := by decide +kernel
theorem one975 : ([Fast.src975,Fast.src976,Fast.src977,Fast.src978] : Bins).all (closed opts3) := by decide +kernel
theorem one979 : ([Fast.src979,Fast.src980,Fast.src981,Fast.src982] : Bins).all (closed opts3) := by decide +kernel
theorem one983 : ([Fast.src983,Fast.src984,Fast.src985,Fast.src986] : Bins).all (closed opts3) := by decide +kernel
theorem one987 : ([Fast.src987,Fast.src988,Fast.src989,Fast.src990] : Bins).all (closed opts3) := by decide +kernel
theorem one991 : ([Fast.src991,Fast.src992,Fast.src993,Fast.src994] : Bins).all (closed opts3) := by decide +kernel
theorem one995 : ([Fast.src995,Fast.src996] : Bins).all (closed opts3) := by decide +kernel
theorem verified959 : ∀ s ∈ pick959, closed opts3 s = true := by
  change ∀ s ∈ (((([Fast.src959,Fast.src960,Fast.src961,Fast.src962] : Bins) ++ ([Fast.src963,Fast.src964,Fast.src965,Fast.src966] : Bins)) ++ (([Fast.src967,Fast.src968,Fast.src969,Fast.src970] : Bins) ++ (([Fast.src971,Fast.src972,Fast.src973,Fast.src974] : Bins) ++ ([Fast.src975,Fast.src976,Fast.src977,Fast.src978] : Bins)))) ++ ((([Fast.src979,Fast.src980,Fast.src981,Fast.src982] : Bins) ++ ([Fast.src983,Fast.src984,Fast.src985,Fast.src986] : Bins)) ++ (([Fast.src987,Fast.src988,Fast.src989,Fast.src990] : Bins) ++ (([Fast.src991,Fast.src992,Fast.src993,Fast.src994] : Bins) ++ ([Fast.src995,Fast.src996] : Bins))))), closed opts3 s = true
  exact (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one959),(List.all_eq_true.mp one963)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one967),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one971),(List.all_eq_true.mp one975)⟩)⟩)⟩),(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one979),(List.all_eq_true.mp one983)⟩),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one987),(List.forall_mem_append.mpr ⟨(List.all_eq_true.mp one991),(List.all_eq_true.mp one995)⟩)⟩)⟩)⟩)
#print axioms verified959
end Best
