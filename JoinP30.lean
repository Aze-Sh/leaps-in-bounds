import Close27
import Firm37
import LowQ27
import LowQ33
import LowQ40
import LowQ46
import LowQ49
import LowQ55
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def costs57 : Bucket := [8594058,17076564,6460973,5581107,10011979,19483285,34475238,36729080,62947072,67076096]
theorem check57 : HOK 10 ref57 costs57 [] := by decide +kernel
theorem pays57 : score 10 104 costs57 := by decide +kernel
def box30 : Bins := [ref30,ref31,ref32,ref33,ref34,ref35,ref36,ref37,ref38,ref39,ref40,ref41,ref42,ref43,ref44,ref45,ref46,ref47,ref48,ref49,ref50,ref51,ref52,ref53,ref54,ref55,ref56,ref57]
theorem closed30 : ∀ v ∈ box30, Exposed 10 104 9 v := by
  intro v m
  simp only [box30,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end30
  · exact direct Stripe.end31
  · exact direct Stripe.end32
  · exact direct Stripe.end33
  · exact direct Stripe.end34
  · exact direct Stripe.end35
  · exact direct Stripe.end36
  · exact direct Stripe.end37
  · exact direct Stripe.end38
  · exact direct Stripe.end39
  · exact direct Stripe.end40
  · exact direct Stripe.end41
  · exact direct Stripe.end42
  · exact direct Stripe.end43
  · exact direct Stripe.end44
  · exact direct Stripe.end45
  · exact direct Stripe.end46
  · exact direct Stripe.end47
  · exact direct Stripe.end48
  · exact direct Stripe.end49
  · exact direct Stripe.end50
  · exact direct Stripe.end51
  · exact direct Stripe.end52
  · exact direct Stripe.end53
  · exact direct Stripe.end54
  · exact direct Stripe.end55
  · exact direct Stripe.end56
  · exact paidFor check57 pays57
#print axioms closed30
end G27
