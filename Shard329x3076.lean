import SC329
import P329x1181
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z3076p0 : Query := first data3076
theorem t3076p0 : Closed data3076 47 0 z3076p0 := Closed.checked 1 0x90001004200540010000005c00b4015802c005400a40140027004c009401200230044004c2007c00f001d0036006800c8018002c0050009801c002e0040007000d001800280048008000a0010001800f0016001c003002000220070420000 (by decide +kernel)
theorem complete3076 : Finished data3076 47 0 := ⟨by decide +kernel, by decide +kernel, t3076p0⟩
#print axioms complete3076
end M329
