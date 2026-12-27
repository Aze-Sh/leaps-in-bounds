import SC329
import P329x166
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1510p0 : Query := first data1510
theorem t1510p0 : Closed data1510 27 0 z1510p0 := Closed.checked 1 0xd0019002a005000980120022006000b80160014100120010007800e001a0030005800a0010001c003000500060008000800000200044420000 (by decide +kernel)
theorem complete1510 : Finished data1510 27 0 := ⟨by decide +kernel, by decide +kernel, t1510p0⟩
#print axioms complete1510
end M329
