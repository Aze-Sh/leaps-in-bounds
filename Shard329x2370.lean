import SC329
import P329x273
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2370p0 : Query := first data2370
theorem t2370p0 : Closed data2370 24 0 z2370p0 := Closed.checked 2 0x1a0024002800a002c0030005800708015002400200008007002e004400780080801000080018001800e00280008000000808c000000b0015002800440080008000c001c210000000000920015 (by decide +kernel)
theorem complete2370 : Finished data2370 24 0 := ⟨by decide +kernel, by decide +kernel, t2370p0⟩
#print axioms complete2370
end M329
