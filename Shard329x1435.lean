import SC329
import P329x1160
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1435p0 : Query := first data1435
theorem t1435p0 : Closed data1435 43 0 z1435p0 := Closed.checked 1 0x20016005c00b000e0002006000404010000d0048003000880100012001400a00120014002000780030026001c002001108022000c008c010801f002a00a4013001d0038006c0138025003c006800c802a00500048230000 (by decide +kernel)
theorem complete1435 : Finished data1435 43 0 := ⟨by decide +kernel, by decide +kernel, t1435p0⟩
#print axioms complete1435
end M329
