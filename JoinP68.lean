import Close27
import LowQ5
import LowQ68
import LowQ74
import LowQ80
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def costs69 : Bucket := [17860932,17441923,9505433,9225539,4442165,5514029,10629214,19223174,33955048,37249264,62947072,67076096]
theorem check69 : HOK 12 ref69 costs69 [] := by decide +kernel
theorem pays69 : score 12 116 costs69 := by decide +kernel
def costs70 : Bucket := [8686784,4662313,9584998,6327081,8983206,17474131,18945365,34709914,35800732,3963104,62947072,67076096]
theorem check70 : HOK 12 ref70 costs70 [] := by decide +kernel
theorem pays70 : score 12 116 costs70 := by decide +kernel
def costs71 : Bucket := [2409604,10011171,18096835,2696473,10621389,17011765,12920878,21514582,34475624,40923248,58752896,67076096]
theorem check71 : HOK 12 ref71 costs71 [] := by decide +kernel
theorem pays71 : score 12 116 costs71 := by decide +kernel
def costs72 : Bucket := [5377576,17172930,4571434,9508177,17371813,9093716,18916455,34644889,35865758,3963104,62947072,67076096]
theorem check72 : HOK 12 ref72 costs72 [] := by decide +kernel
theorem pays72 : score 12 116 costs72 := by decide +kernel
def costs74 : Bucket := [5377576,8784321,4571433,17896786,10527846,8983207,17482325,34644890,35865756,3963104,62947072,67076096]
theorem check74 : HOK 12 ref74 costs74 [] := by decide +kernel
theorem pays74 : score 12 116 costs74 := by decide +kernel
def costs76 : Bucket := [33752408,33852068,6362646,17371493,17867417,10529066,4899095,9781803,19287244,37253360,62947072,67076096]
theorem check76 : HOK 12 ref76 costs76 [] := by decide +kernel
theorem pays76 : score 12 116 costs76 := by decide +kernel
def costs77 : Bucket := [5313192,4852162,6333546,8785445,17110353,33858452,9027879,18006617,35865758,3963104,62947072,67076096]
theorem check77 : HOK 12 ref77 costs77 [] := by decide +kernel
theorem pays77 : score 12 116 costs77 := by decide +kernel
def costs80 : Bucket := [4530856,4754625,5390697,10521382,17207890,9114663,34705813,18949466,35800732,3963104,62947072,67076096]
theorem check80 : HOK 12 ref80 costs80 [] := by decide +kernel
theorem pays80 : score 12 116 costs80 := by decide +kernel
def box68 : Bins := [ref68,ref69,ref70,ref71,ref72,ref73,ref74,ref75,ref76,ref77,ref78,ref79,ref80,ref81,ref82,ref83,ref84,ref85,ref86,ref87,ref88,ref89,ref90,ref91]
theorem closed68 : ∀ v ∈ box68, Exposed 12 116 15 v := by
  intro v m
  simp only [box68,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end67
  · exact paidFor check69 pays69
  · exact paidFor check70 pays70
  · exact paidFor check71 pays71
  · exact paidFor check72 pays72
  · exact direct Stripe.end68
  · exact paidFor check74 pays74
  · exact direct Stripe.end69
  · exact paidFor check76 pays76
  · exact paidFor check77 pays77
  · exact direct Stripe.end70
  · exact direct Stripe.end71
  · exact paidFor check80 pays80
  · exact direct Stripe.end72
  · exact direct Stripe.end73
  · exact direct Stripe.end74
  · exact direct Stripe.end75
  · exact direct Stripe.end76
  · exact direct Stripe.end77
  · exact direct Stripe.end78
  · exact direct Stripe.end79
  · exact direct Stripe.end80
  · exact direct Stripe.end81
  · exact direct Stripe.end82
#print axioms closed68
end G27
