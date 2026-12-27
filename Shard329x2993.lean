import SC329
import P329x354
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2993p0 : Query := first data2993
theorem t2993p0 : Closed data2993 36 0 z2993p0 := Closed.checked 1 0x58009000a0004007c00e801b002e004c006800b003000302006800a000e000c008400f001c001e00400110001004600440068400a80030040002400280040032003000380000010002c230000 (by decide +kernel)
theorem complete2993 : Finished data2993 36 0 := ⟨by decide +kernel, by decide +kernel, t2993p0⟩
#print axioms complete2993
end M329
