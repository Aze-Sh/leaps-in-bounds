import SC329
import P329x1180
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3073p0 : Query := first data3073
theorem t3073p0 : Closed data3073 34 0 z3073p0 := Closed.checked 2 0x8000b80100016002000f801600240044007800d00161003a0054007000a000e006c00a000400000014001800b08018002600300048001003c006800c80060004008400584600000000000000015001e (by decide +kernel)
theorem complete3073 : Finished data3073 34 0 := ⟨by decide +kernel, by decide +kernel, t3073p0⟩
#print axioms complete3073
end M329
