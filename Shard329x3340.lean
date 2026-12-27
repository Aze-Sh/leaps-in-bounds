import SC329
import P329x392
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3340p0 : Query := first data3340
theorem t3340p0 : Closed data3340 35 0 z3340p0 := Closed.checked 1 0x380190042008800f801e00280020010001c002400680060400b0000002e0054003001b0022003c000801d00140024005800d0801800260010001800e00040014006801000180028230000 (by decide +kernel)
theorem complete3340 : Finished data3340 35 0 := ⟨by decide +kernel, by decide +kernel, t3340p0⟩
#print axioms complete3340
end M329
