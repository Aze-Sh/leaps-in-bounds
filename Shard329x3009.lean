import SC329
import P329x357
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3009p0 : Query := first data3009
theorem t3009p0 : Closed data3009 17 0 z3009p0 := Closed.checked 1 0x140038006800c002000142002c00780080004001c00280060800600020024001800400000018230000 (by decide +kernel)
theorem complete3009 : Finished data3009 17 0 := ⟨by decide +kernel, by decide +kernel, t3009p0⟩
#print axioms complete3009
end M329
