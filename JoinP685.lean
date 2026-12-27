import Close27
import Firm556
import Firm557
import Firm558
import Firm561
import Firm562
import Firm564
import Firm565
import Firm566
import Firm567
import Firm569
import Firm570
import Firm571
import Firm572
import Firm573
import Firm574
import Firm575
import Firm576
import Firm577
import Firm578
import LowQ532
import LowQ539
import LowQ545
import LowQ551
import LowQ560
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def costs728 : Bucket := [2507285,3188757,4768811,5313123,33722066,17146540,9123145,17979790,35414512,65043968,67076096]
theorem check728 : HOK 11 ref728 costs728 [] := by decide +kernel
theorem pays728 : score 11 109 costs728 := by decide +kernel
def costs729 : Bucket := [3216419,2761251,4754461,4608345,9489221,17388174,17966486,33785576,35404016,65027840,67092480]
theorem check729 : HOK 11 ref729 costs729 [] := by decide +kernel
theorem pays729 : score 11 109 costs729 := by decide +kernel
def costs730 : Bucket := [2770979,3223587,8950361,4572741,8791197,17378062,18010390,33758696,35414512,65043968,67076096]
theorem check730 : HOK 11 ref730 costs730 [] := by decide +kernel
theorem pays730 : score 11 109 costs730 := by decide +kernel
def costs731 : Bucket := [3162921,2331689,4491942,4792678,8737363,9473365,17355162,17901212,35535072,65027840,67092480]
theorem check731 : HOK 11 ref731 costs731 [] := by decide +kernel
theorem pays731 : score 11 109 costs731 := by decide +kernel
def costs732 : Bucket := [2408997,2761893,5287966,4525334,8792651,9028697,33724258,18045324,35414512,65043968,67076096]
theorem check732 : HOK 11 ref732 costs732 [] := by decide +kernel
theorem pays732 : score 11 109 costs732 := by decide +kernel
def box685 : Bins := [ref685,ref686,ref687,ref688,ref689,ref690,ref691,ref692,ref693,ref694,ref695,ref696,ref697,ref698,ref699,ref700,ref701,ref702,ref703,ref704,ref705,ref706,ref707,ref708,ref709,ref710,ref711,ref712,ref713,ref714,ref715,ref716,ref717,ref718,ref719,ref720,ref721,ref722,ref723,ref724,ref725,ref726,ref727,ref728,ref729,ref730,ref731,ref732]
theorem closed685 : ∀ v ∈ box685, Exposed 11 109 13 v := by
  intro v m
  simp only [box685,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end536
  · exact direct Stripe.end537
  · exact direct Stripe.end538
  · exact direct Stripe.end539
  · exact direct Stripe.end540
  · exact direct Stripe.end541
  · exact direct Stripe.end542
  · exact direct Stripe.end543
  · exact direct Stripe.end544
  · exact direct Stripe.end545
  · exact direct Stripe.end546
  · exact direct Stripe.end547
  · exact direct Stripe.end548
  · exact direct Stripe.end549
  · exact direct Stripe.end550
  · exact direct Stripe.end551
  · exact direct Stripe.end552
  · exact direct Stripe.end553
  · exact direct Stripe.end554
  · exact direct Stripe.end555
  · exact direct Stripe.end556
  · exact direct Stripe.end557
  · exact direct Stripe.end558
  · exact direct Stripe.end559
  · exact direct Stripe.end560
  · exact direct Stripe.end561
  · exact direct Stripe.end562
  · exact direct Stripe.end563
  · exact direct Stripe.end564
  · exact direct Stripe.end565
  · exact direct Stripe.end566
  · exact direct Stripe.end567
  · exact direct Stripe.end568
  · exact direct Stripe.end569
  · exact direct Stripe.end570
  · exact direct Stripe.end571
  · exact direct Stripe.end572
  · exact direct Stripe.end573
  · exact direct Stripe.end574
  · exact direct Stripe.end575
  · exact direct Stripe.end576
  · exact direct Stripe.end577
  · exact direct Stripe.end578
  · exact paidFor check728 pays728
  · exact paidFor check729 pays729
  · exact paidFor check730 pays730
  · exact paidFor check731 pays731
  · exact paidFor check732 pays732
#print axioms closed685
end G27
