import SC329
import P329x171
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1545p0 : Query := first data1545
theorem t1545p0 : Closed data1545 40 0 z1545p0 := Closed.checked 1 0x34005001f0032004c00880080008000800c0014000a0054001800e0800e0012001c00d801700240030003001c0034002c00f00160020003c0078400e8001004a00900110021004e009801180200000002c230000 (by decide +kernel)
theorem complete1545 : Finished data1545 40 0 := ⟨by decide +kernel, by decide +kernel, t1545p0⟩
#print axioms complete1545
end M329
