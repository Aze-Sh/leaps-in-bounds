import SC329
import P329x362
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3040p0 : Query := first data3040
theorem t3040p0 : Closed data3040 48 0 z3040p0 := Closed.checked 1 0xb8016802c005600a80148028004e0098012802400440084010001f003c007400e001b0034006400c0017002c005400a001300220040007800e001a0030005800a001200200038006000a00100018002000200000178023002400c0410000 (by decide +kernel)
theorem complete3040 : Finished data3040 48 0 := ⟨by decide +kernel, by decide +kernel, t3040p0⟩
#print axioms complete3040
end M329
