import SC329
import P329x1171
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z2718p0 : Query := first data2718
theorem t2718p0 : Closed data2718 31 0 z2718p0 := Closed.checked 1 0xd000c00300054009001000140024002801900141001e003400f001b002c005000980020038005c00e800b001810022000c0070006000200000040004000e0024230000 (by decide +kernel)
theorem complete2718 : Finished data2718 31 0 := ⟨by decide +kernel, by decide +kernel, t2718p0⟩
#print axioms complete2718
end M329
