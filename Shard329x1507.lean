import SC329
import P329x165
namespace M329
set_option maxHeartbeats 600000000
set_option maxRecDepth 180000
def z1507p0 : Query := first data1507
theorem t1507p0 : Closed data1507 23 0 z1507p0 := Closed.checked 1 0x5800800000044007800a000800340048010001410018001c0070002002c0004003040030003000a004c00a80140024001c230000 (by decide +kernel)
theorem complete1507 : Finished data1507 23 0 := ⟨by decide +kernel, by decide +kernel, t1507p0⟩
#print axioms complete1507
end M329
