import SC329
import P329x3
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z64p0 : Query := first data64
theorem t64p0 : Closed data64 22 0 z64p0 := Closed.checked 1 0x20020002c0020013002400440038400a000c000c001400180010000001c2005400700090010003c006800a000e0020230000 (by decide +kernel)
theorem complete64 : Finished data64 22 0 := ⟨by decide +kernel, by decide +kernel, t64p0⟩
#print axioms complete64
end M329
