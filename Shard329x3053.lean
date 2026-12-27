import SC329
import P329x1178
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3053p0 : Query := first data3053
theorem t3053p0 : Closed data3053 27 0 z3053p0 := Closed.checked 1 0xd00190030005c00b00150028004c0090011001410020003c006800c001600280048008000e00180028004000600080008000001c0044420000 (by decide +kernel)
theorem complete3053 : Finished data3053 27 0 := ⟨by decide +kernel, by decide +kernel, t3053p0⟩
#print axioms complete3053
end M329
