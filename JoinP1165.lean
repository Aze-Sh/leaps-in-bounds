import Close27
import Firm720
import Firm724
import Firm726
import Firm727
import Firm728
import Firm730
import Firm732
import Firm736
import Firm738
import Firm739
import Firm740
import Firm741
import Firm742
import Firm744
import Firm745
import Firm746
import LowQ705
import LowQ711
import LowQ717
import LowQ725
import LowQ737
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def costs1166 : Bucket := [33751754,10539533,1330446,4491827,4871331,9249177,17928534,19277412,37238904,62930816,67092480]
theorem check1166 : HOK 11 ref1166 costs1166 [] := by decide +kernel
theorem pays1166 : score 11 109 costs1166 := by decide +kernel
def costs1167 : Bucket := [33718968,6312471,9192289,4923797,10587299,17877338,1381678,19277388,37238896,62930816,67092480]
theorem check1167 : HOK 11 ref1167 costs1167 [] := by decide +kernel
theorem pays1167 : score 11 109 costs1167 := by decide +kernel
def costs1168 : Bucket := [10511114,4605601,4794451,17140237,9081035,17966428,34654630,35852854,3939384,62922688,67100672]
theorem check1168 : HOK 11 ref1168 costs1168 [] := by decide +kernel
theorem pays1168 : score 11 109 costs1168 := by decide +kernel
def costs1169 : Bucket := [18891932,34116006,8785193,4559891,4868818,9523789,17998613,35857510,3946616,62930816,67092480]
theorem check1169 : HOK 11 ref1169 costs1169 [] := by decide +kernel
theorem pays1169 : score 11 109 costs1169 := by decide +kernel
def costs1170 : Bucket := [17892121,4743339,8806678,4558147,10521269,17470618,34656620,35857996,3946608,62930816,67092480]
theorem check1170 : HOK 11 ref1170 costs1170 [] := by decide +kernel
theorem pays1170 : score 11 109 costs1170 := by decide +kernel
def costs1172 : Bucket := [17122826,4818085,4598356,10527501,9064649,34628947,17992106,35852851,3939388,62922688,67100672]
theorem check1172 : HOK 11 ref1172 costs1172 [] := by decide +kernel
theorem pays1172 : score 11 109 costs1172 := by decide +kernel
def costs1173 : Bucket := [4853955,10506782,17113261,33866196,5327689,9014450,17995045,35857990,3946616,62930816,67092480]
theorem check1173 : HOK 11 ref1173 costs1173 [] := by decide +kernel
theorem pays1173 : score 11 109 costs1173 := by decide +kernel
def costs1179 : Bucket := [33719089,6316683,9196054,4917575,10587285,17879468,1385818,19269228,37238896,62930816,67092480]
theorem check1179 : HOK 11 ref1179 costs1179 [] := by decide +kernel
theorem pays1179 : score 11 109 costs1179 := by decide +kernel
def costs1191 : Bucket := [10619939,17387814,5346325,4852124,185035,9724461,19178694,34015088,37238904,62930816,67092480]
theorem check1191 : HOK 11 ref1191 costs1191 [] := by decide +kernel
theorem pays1191 : score 11 109 costs1191 := by decide +kernel
def box1165 : Bins := [ref1165,ref1166,ref1167,ref1168,ref1169,ref1170,ref1171,ref1172,ref1173,ref1174,ref1175,ref1176,ref1177,ref1178,ref1179,ref1180,ref1181,ref1182,ref1183,ref1184,ref1185,ref1186,ref1187,ref1188,ref1189,ref1190,ref1191,ref1192,ref1193,ref1194,ref1195,ref1196,ref1197,ref1198,ref1199,ref1200,ref1201,ref1202,ref1203,ref1204,ref1205,ref1206,ref1207,ref1208,ref1209,ref1210,ref1211,ref1212]
theorem closed1165 : ∀ v ∈ box1165, Exposed 11 109 13 v := by
  intro v m
  simp only [box1165,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end708
  · exact paidFor check1166 pays1166
  · exact paidFor check1167 pays1167
  · exact paidFor check1168 pays1168
  · exact paidFor check1169 pays1169
  · exact paidFor check1170 pays1170
  · exact direct Stripe.end709
  · exact paidFor check1172 pays1172
  · exact paidFor check1173 pays1173
  · exact direct Stripe.end710
  · exact direct Stripe.end711
  · exact direct Stripe.end712
  · exact direct Stripe.end713
  · exact direct Stripe.end714
  · exact paidFor check1179 pays1179
  · exact direct Stripe.end715
  · exact direct Stripe.end716
  · exact direct Stripe.end717
  · exact direct Stripe.end718
  · exact direct Stripe.end719
  · exact direct Stripe.end720
  · exact direct Stripe.end721
  · exact direct Stripe.end722
  · exact direct Stripe.end723
  · exact direct Stripe.end724
  · exact direct Stripe.end725
  · exact paidFor check1191 pays1191
  · exact direct Stripe.end726
  · exact direct Stripe.end727
  · exact direct Stripe.end728
  · exact direct Stripe.end729
  · exact direct Stripe.end730
  · exact direct Stripe.end731
  · exact direct Stripe.end732
  · exact direct Stripe.end733
  · exact direct Stripe.end734
  · exact direct Stripe.end735
  · exact direct Stripe.end736
  · exact direct Stripe.end737
  · exact direct Stripe.end738
  · exact direct Stripe.end739
  · exact direct Stripe.end740
  · exact direct Stripe.end741
  · exact direct Stripe.end742
  · exact direct Stripe.end743
  · exact direct Stripe.end744
  · exact direct Stripe.end745
  · exact direct Stripe.end746
#print axioms closed1165
end G27
