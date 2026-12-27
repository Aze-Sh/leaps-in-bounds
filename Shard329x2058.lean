import SC329
import P329x230
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2058p0 : Query := first data2058
theorem t2058p0 : Closed data2058 35 0 z2058p0 := Closed.checked 1 0x220042008000f801e003a007000d801a0032006000b8016002a005000980120022004c20040007800c001600280048008000e0018002800400060008000800d001c0040420000 (by decide +kernel)
theorem complete2058 : Finished data2058 35 0 := ⟨by decide +kernel, by decide +kernel, t2058p0⟩
#print axioms complete2058
end M329
