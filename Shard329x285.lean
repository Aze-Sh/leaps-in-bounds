import SC329
import P329x23
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z285p0 : Query := first data285
theorem t285p0 : Closed data285 10 0 z285p0 := Closed.checked 1 0x7000c001400200030004001820024004000100000010220000 (by decide +kernel)
theorem complete285 : Finished data285 10 0 := ⟨by decide +kernel, by decide +kernel, t285p0⟩
#print axioms complete285
end M329
