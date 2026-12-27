import SC329
import P329x281
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2432p0 : Query := first data2432
theorem t2432p0 : Closed data2432 12 0 z2432p0 := Closed.checked 1 0x200050009000e00102001800280020016001020000001800100080010230000 (by decide +kernel)
theorem complete2432 : Finished data2432 12 0 := ⟨by decide +kernel, by decide +kernel, t2432p0⟩
#print axioms complete2432
end M329
