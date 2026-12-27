import Close27
import Firm58
import Firm59
import Firm60
import Firm61
import Firm63
import Firm66
import LowQ55
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def box58 : Bins := [ref58,ref59,ref60,ref61,ref62,ref63,ref64,ref65,ref66,ref67]
theorem closed58 : ∀ v ∈ box58, Exposed 11 110 12 v := by
  intro v m
  simp only [box58,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end57
  · exact direct Stripe.end58
  · exact direct Stripe.end59
  · exact direct Stripe.end60
  · exact direct Stripe.end61
  · exact direct Stripe.end62
  · exact direct Stripe.end63
  · exact direct Stripe.end64
  · exact direct Stripe.end65
  · exact direct Stripe.end66
#print axioms closed58
end G27
