import SC329
import P329x229
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2051p0 : Query := first data2051
theorem t2051p0 : Closed data2051 22 0 z2051p0 := Closed.checked 1 0x12000a000c00100000026002c003840030011001c000400400070008001c20050007800c00120034008000a002a0020230000 (by decide +kernel)
theorem complete2051 : Finished data2051 22 0 := ⟨by decide +kernel, by decide +kernel, t2051p0⟩
#print axioms complete2051
end M329
