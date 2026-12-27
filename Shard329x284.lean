import SC329
import P329x23
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z284p0 : Query := first data284
theorem t284p0 : Closed data284 10 0 z284p0 := Closed.checked 1 0x6001200200018400000030004000c20014002000700020010230000 (by decide +kernel)
theorem complete284 : Finished data284 10 0 := ⟨by decide +kernel, by decide +kernel, t284p0⟩
#print axioms complete284
end M329
