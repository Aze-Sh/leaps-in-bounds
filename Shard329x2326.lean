import SC329
import P329x265
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2326p0 : Query := first data2326
theorem t2326p0 : Closed data2326 46 0 z2326p0 := Closed.checked 1 0x20026000c00f800e00520094012002300400044008000d0016002401400100801e001000000130021003a0050009000c000c00a8013800f005800ac01100100800a00380010000802d000a001c00b8018002a005800c801b00340038230000 (by decide +kernel)
theorem complete2326 : Finished data2326 46 0 := ⟨by decide +kernel, by decide +kernel, t2326p0⟩
#print axioms complete2326
end M329
