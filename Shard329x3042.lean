import SC329
import P329x1177
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3042p0 : Query := first data3042
theorem t3042p0 : Closed data3042 36 0 z3042p0 := Closed.checked 1 0x8c00f001c0034006000b00140022003c0058009000c00100010022001c003400380120801f003a006c00c8017002a004c008000c00140020002800300000084000802000240048420000 (by decide +kernel)
theorem complete3042 : Finished data3042 36 0 := ⟨by decide +kernel, by decide +kernel, t3042p0⟩
#print axioms complete3042
end M329
