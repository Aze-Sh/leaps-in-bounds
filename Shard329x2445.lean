import SC329
import P329x282
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2445p0 : Query := first data2445
theorem t2445p0 : Closed data2445 41 0 z2445p0 := Closed.checked 1 0x42007800d8017000a0008011000a004c003c007000c000c00000070400f801d001a000c011801c001600240038004004000440080008001c10032005800c0001004a004c014001a0028009c009001500480034230000 (by decide +kernel)
theorem complete2445 : Finished data2445 41 0 := ⟨by decide +kernel, by decide +kernel, t2445p0⟩
#print axioms complete2445
end M329
