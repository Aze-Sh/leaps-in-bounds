import SC329
import P329x40
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z480p0 : Query := first data480
theorem t480p0 : Closed data480 41 0 z480p0 := Closed.checked 1 0x40007000a800e001a002400380020048005c0130023004400342009c00f801b0022004c0058008000c0004000001600300010005000e08025003c0068008000c0006008400e80140024003c00c800500500038230000 (by decide +kernel)
theorem complete480 : Finished data480 41 0 := ⟨by decide +kernel, by decide +kernel, t480p0⟩
#print axioms complete480
end M329
