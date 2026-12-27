import Close27
import LowQ11
import LowQ17
import LowQ21
import LowQ27
import LowQ4
import LowQ5
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def box0 : Bins := [ref0,ref1,ref2,ref3,ref4,ref5,ref6,ref7,ref8,ref9,ref10,ref11,ref12,ref13,ref14,ref15,ref16,ref17,ref18,ref19,ref20,ref21,ref22,ref23,ref24,ref25,ref26,ref27,ref28,ref29]
theorem closed0 : ∀ v ∈ box0, Exposed 10 104 9 v := by
  intro v m
  simp only [box0,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end0
  · exact direct Stripe.end1
  · exact direct Stripe.end2
  · exact direct Stripe.end3
  · exact direct Stripe.end4
  · exact direct Stripe.end5
  · exact direct Stripe.end6
  · exact direct Stripe.end7
  · exact direct Stripe.end8
  · exact direct Stripe.end9
  · exact direct Stripe.end10
  · exact direct Stripe.end11
  · exact direct Stripe.end12
  · exact direct Stripe.end13
  · exact direct Stripe.end14
  · exact direct Stripe.end15
  · exact direct Stripe.end16
  · exact direct Stripe.end17
  · exact direct Stripe.end18
  · exact direct Stripe.end19
  · exact direct Stripe.end20
  · exact direct Stripe.end21
  · exact direct Stripe.end22
  · exact direct Stripe.end23
  · exact direct Stripe.end24
  · exact direct Stripe.end25
  · exact direct Stripe.end26
  · exact direct Stripe.end27
  · exact direct Stripe.end28
  · exact direct Stripe.end29
#print axioms closed0
end G27
