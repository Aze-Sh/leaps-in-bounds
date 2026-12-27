import SC329
import P329x1178
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3056p0 : Query := first data3056
theorem t3056p0 : Closed data3056 48 0 z3056p0 := Closed.checked 1 0xbc017002d005800a80148028004e0098012802400440084010001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c0014002000300040004000002b004600c0410000 (by decide +kernel)
theorem complete3056 : Finished data3056 48 0 := ⟨by decide +kernel, by decide +kernel, t3056p0⟩
#print axioms complete3056
end M329
