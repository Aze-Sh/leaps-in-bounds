import SC329
import P329x46
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z531p0 : Query := first data531
theorem t531p0 : Closed data531 19 0 z531p0 := Closed.checked 1 0x9000108010001e0038006800c001600280048008000e0018002800400060008000800000220048420000 (by decide +kernel)
theorem complete531 : Finished data531 19 0 := ⟨by decide +kernel, by decide +kernel, t531p0⟩
#print axioms complete531
end M329
