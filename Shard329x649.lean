import SC329
import P329x59
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z649p0 : Query := first data649
theorem t649p0 : Closed data649 37 0 z649p0 := Closed.checked 1 0x3000300050007000a007800c80170008000400a0006001810026002000000120012000c012002300440084010001f003400342003c006801d0016003800d800200220058008001c002a0030230000 (by decide +kernel)
theorem complete649 : Finished data649 37 0 := ⟨by decide +kernel, by decide +kernel, t649p0⟩
#print axioms complete649
end M329
