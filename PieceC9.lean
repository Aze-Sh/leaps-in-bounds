import FamilyLists
namespace Fast
open F5
set_option maxHeartbeats 60000000
set_option maxRecDepth 62000
def trC9 : TreeQ := (.b 3840 (.b 3264 (.b 3120 (.b 3084 (.b 3075 (.b 960 (.b 816 (.b 780 (.b 771 (.b 240 (.b 204 (.b 195 (.b 60 (.b 51 (.b 15 (.w 205163983024656 205163983024656 0 36485634846548906633991799739614356408352) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)
theorem checkC9 : qOK 12 fifteen [409,614,1114,1349,1442,1577,1684,2213,2326,2408,2641,2698] (candidates 12 4 [409,614,1114,1349,1442,1577,1684,2213,2326,2408,2641,2698]) 15 trC9 := by decide +kernel
#print axioms checkC9
end Fast
