import SC329
import P329x389
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3313p0 : Query := first data3313
theorem t3313p0 : Closed data3313 19 0 z3313p0 := Closed.checked 1 0x600120022003c0070010000c1001000080050006000a00040030400680070016001000180090000001c230000 (by decide +kernel)
theorem complete3313 : Finished data3313 19 0 := ⟨by decide +kernel, by decide +kernel, t3313p0⟩
#print axioms complete3313
end M329
