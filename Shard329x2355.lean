import SC329
import P329x270
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2355p0 : Query := first data2355
theorem t2355p0 : Closed data2355 32 0 z2355p0 := Closed.checked 1 0x7c00e801c0036006800c8018002e005800a8014002600480088010001c0034006000b001400240040007000c0014002000300040004000001e001e0080410000 (by decide +kernel)
theorem complete2355 : Finished data2355 32 0 := ⟨by decide +kernel, by decide +kernel, t2355p0⟩
#print axioms complete2355
end M329
