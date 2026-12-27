import SC329
import P329x1180
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3074p0 : Query := first data3074
theorem t3074p0 : Closed data3074 26 0 z3074p0 := Closed.checked 1 0x190030005c00b0014002600480088010001e0038006800c001600280048008000e00180028004000600080008000002a0068410000 (by decide +kernel)
theorem complete3074 : Finished data3074 26 0 := ⟨by decide +kernel, by decide +kernel, t3074p0⟩
#print axioms complete3074
end M329
