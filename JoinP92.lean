import Close27
import LowQ80
import LowQ86
import LowQ92
import LowQ98
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def costs108 : Bucket := [12735118,9768022,17998186,19417524,35952184,38348736,15523,115475,918117,7341325,58720473,67106817]
theorem check108 : HOK 12 ref108 costs108 [] := by decide +kernel
theorem pays108 : score 12 116 costs108 := by decide +kernel
def box92 : Bins := [ref92,ref93,ref94,ref95,ref96,ref97,ref98,ref99,ref100,ref101,ref102,ref103,ref104,ref105,ref106,ref107,ref108]
theorem closed92 : ∀ v ∈ box92, Exposed 12 116 15 v := by
  intro v m
  simp only [box92,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end83
  · exact direct Stripe.end84
  · exact direct Stripe.end85
  · exact direct Stripe.end86
  · exact direct Stripe.end87
  · exact direct Stripe.end88
  · exact direct Stripe.end89
  · exact direct Stripe.end90
  · exact direct Stripe.end91
  · exact direct Stripe.end92
  · exact direct Stripe.end93
  · exact direct Stripe.end94
  · exact direct Stripe.end95
  · exact direct Stripe.end96
  · exact direct Stripe.end97
  · exact direct Stripe.end98
  · exact paidFor check108 pays108
#print axioms closed92
end G27
