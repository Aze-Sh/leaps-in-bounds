import SC329
import P329x1162
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1559p0 : Query := first data1559
theorem t1559p0 : Closed data1559 38 0 z1559p0 := Closed.checked 1 0xb0024004400500100012003c007000d001800282000c00280070000005c00100040002009401200220042008000f801e003a007000d801a0032006000b00150028004c004000600460070420000 (by decide +kernel)
theorem complete1559 : Finished data1559 38 0 := ⟨by decide +kernel, by decide +kernel, t1559p0⟩
#print axioms complete1559
end M329
