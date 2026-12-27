import Close27
import Firm795
import Firm796
import Firm797
import Firm801
import Firm802
import Firm803
import Firm807
import Firm808
import Firm809
import Firm810
import Firm814
import Firm816
import Firm817
import Firm818
import Firm824
import Firm825
import Firm826
import Firm827
import Firm828
import Firm830
import Firm831
import Firm841
import LowQ798
import LowQ811
import LowQ821
import LowQ834
import LowQ840
namespace G27
open F5 (Bucket Bins)
set_option maxHeartbeats 64000000
set_option maxRecDepth 38000
def costs1308 : Bucket := [5267726,10537490,4493865,33768092,4850867,17402315,9770325,19277414,37238904,62930816,67092480]
theorem check1308 : HOK 11 ref1308 costs1308 [] := by decide +kernel
theorem pays1308 : score 11 109 costs1308 := by decide +kernel
def box1261 : Bins := [ref1261,ref1262,ref1263,ref1264,ref1265,ref1266,ref1267,ref1268,ref1269,ref1270,ref1271,ref1272,ref1273,ref1274,ref1275,ref1276,ref1277,ref1278,ref1279,ref1280,ref1281,ref1282,ref1283,ref1284,ref1285,ref1286,ref1287,ref1288,ref1289,ref1290,ref1291,ref1292,ref1293,ref1294,ref1295,ref1296,ref1297,ref1298,ref1299,ref1300,ref1301,ref1302,ref1303,ref1304,ref1305,ref1306,ref1307,ref1308]
theorem closed1261 : ∀ v ∈ box1261, Exposed 11 109 13 v := by
  intro v m
  simp only [box1261,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct Stripe.end795
  · exact direct Stripe.end796
  · exact direct Stripe.end797
  · exact direct Stripe.end798
  · exact direct Stripe.end799
  · exact direct Stripe.end800
  · exact direct Stripe.end801
  · exact direct Stripe.end802
  · exact direct Stripe.end803
  · exact direct Stripe.end804
  · exact direct Stripe.end805
  · exact direct Stripe.end806
  · exact direct Stripe.end807
  · exact direct Stripe.end808
  · exact direct Stripe.end809
  · exact direct Stripe.end810
  · exact direct Stripe.end811
  · exact direct Stripe.end812
  · exact direct Stripe.end813
  · exact direct Stripe.end814
  · exact direct Stripe.end815
  · exact direct Stripe.end816
  · exact direct Stripe.end817
  · exact direct Stripe.end818
  · exact direct Stripe.end819
  · exact direct Stripe.end820
  · exact direct Stripe.end821
  · exact direct Stripe.end822
  · exact direct Stripe.end823
  · exact direct Stripe.end824
  · exact direct Stripe.end825
  · exact direct Stripe.end826
  · exact direct Stripe.end827
  · exact direct Stripe.end828
  · exact direct Stripe.end829
  · exact direct Stripe.end830
  · exact direct Stripe.end831
  · exact direct Stripe.end832
  · exact direct Stripe.end833
  · exact direct Stripe.end834
  · exact direct Stripe.end835
  · exact direct Stripe.end836
  · exact direct Stripe.end837
  · exact direct Stripe.end838
  · exact direct Stripe.end839
  · exact direct Stripe.end840
  · exact direct Stripe.end841
  · exact paidFor check1308 pays1308
#print axioms closed1261
end G27
